#!/usr/bin/env python3
"""Convert CaDiCaL binary LRAT (.blrat) to ASCII LRAT (.alrat) for dual verification via lrat-check.

Binary LRAT encoding (CaDiCaL 3.1.0 / cake_lpr standard):
  - 'a' (0x61): add clause: ULEB128(2*id), ULEB128-encoded lits terminated by 0x00,
    ULEB128-encoded hints terminated by 0x00.
    Signed integer decoding: val = uleb128(); signed = -(val >> 1) if (val & 1) else (val >> 1).
  - 'd' (0x64): delete clauses: ULEB128(2*id) values terminated by 0x00.
    In ASCII LRAT, deletion lines are prefixed with `<last_id> d <id1> <id2> ... 0`.
"""
from __future__ import annotations

import pathlib
import sys


def convert_blrat_to_alrat(src_path: pathlib.Path, dst_path: pathlib.Path, initial_last_id: int = 0) -> tuple[int, int]:
    data = src_path.read_bytes()
    n = len(data)
    pos = 0
    last_id = initial_last_id
    adds = 0
    dels = 0

    def read_uleb() -> int:
        nonlocal pos
        res = 0
        shift = 0
        while True:
            if pos >= n:
                raise ValueError("unexpected EOF in binary LRAT ULEB128")
            b = data[pos]
            pos += 1
            res |= (b & 0x7F) << shift
            if (b & 0x80) == 0:
                return res
            shift += 7

    def decode_signed(u: int) -> int:
        return -(u >> 1) if (u & 1) else (u >> 1)

    with open(dst_path, "w", encoding="utf-8") as out:
        while pos < n:
            tag = data[pos]
            pos += 1
            if tag == 0x61:  # 'a'
                cid_u = read_uleb()
                cid = decode_signed(cid_u)
                if cid <= 0:
                    raise ValueError(f"invalid add clause id {cid} (raw {cid_u})")
                last_id = cid
                lits = []
                while True:
                    u = read_uleb()
                    if u == 0:
                        break
                    lits.append(str(decode_signed(u)))
                hints = []
                while True:
                    u = read_uleb()
                    if u == 0:
                        break
                    hints.append(str(decode_signed(u)))
                parts = [str(cid)]
                if lits:
                    parts.extend(lits)
                parts.append("0")
                if hints:
                    parts.extend(hints)
                parts.append("0")
                out.write(" ".join(parts) + "\n")
                adds += 1
            elif tag == 0x64:  # 'd'
                dids = []
                while True:
                    u = read_uleb()
                    if u == 0:
                        break
                    dids.append(str(decode_signed(u)))
                if dids:
                    out.write(f"{last_id} d " + " ".join(dids) + " 0\n")
                    dels += len(dids)
            else:
                raise ValueError(f"unknown binary LRAT tag 0x{tag:02x} at byte {pos - 1}")
    return adds, dels


if __name__ == "__main__":
    if len(sys.argv) < 3:
        print("Usage: blrat_to_alrat.py <in.blrat> <out.alrat> [nclauses]", file=sys.stderr)
        sys.exit(2)
    init_id = int(sys.argv[3]) if len(sys.argv) > 3 else 0
    a, d = convert_blrat_to_alrat(pathlib.Path(sys.argv[1]), pathlib.Path(sys.argv[2]), init_id)
    print(f"CONVERTED adds={a} dels={d}")
