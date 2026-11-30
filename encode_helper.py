#!/usr/bin/env python3
"""Isolated subprocess helper for untrusted AI-generated SAT encoders/decoders.

Invoked by kvm_eval_worker.py under RLIMIT_CPU + RLIMIT_AS so runaway loops,
excessive memory allocations, import errors, syntax errors, or sys.exit()
inside AI-generated modules cannot hang or crash the KVM evaluator.
"""
from __future__ import annotations

import importlib.util
import json
import pathlib
import pickle
import sys

sys.path.insert(0, "/job")
import families


def _load_fns(enc_type: str, fam_name: str, enc_path: str):
    if enc_type == "direct":
        fam = families.FAMILIES[fam_name]
        return fam["direct"], fam["decode"]
    if enc_type == "reference":
        fam = families.FAMILIES[fam_name]
        return fam["reference"], fam["decode"]
    if enc_type == "file":
        p = pathlib.Path(enc_path)
        if not p.is_file():
            raise FileNotFoundError(f"encoder file missing: {p}")
        spec = importlib.util.spec_from_file_location("ai_encoder_mod", str(p))
        if spec is None or spec.loader is None:
            raise RuntimeError(f"cannot load spec from {p}")
        mod = importlib.util.module_from_spec(spec)
        spec.loader.exec_module(mod)
        if not hasattr(mod, "encode") or not hasattr(mod, "decode"):
            raise AttributeError("encoder module missing encode or decode function")
        return mod.encode, mod.decode
    raise ValueError(f"unknown enc_type: {enc_type}")


def cmd_encode(enc_type: str, fam_name: str, enc_path: str, inst_path: str, cnf_out: str, meta_out: str) -> int:
    inst = json.loads(pathlib.Path(inst_path).read_text(encoding="utf-8"))
    encode_fn, _ = _load_fns(enc_type, fam_name, enc_path)
    res = encode_fn(inst)
    if not isinstance(res, tuple) or len(res) != 3:
        raise TypeError("encode() must return a 3-tuple (nvars, clauses, meta)")
    nvars, clauses, meta = res
    if not isinstance(nvars, int) or isinstance(nvars, bool) or nvars < 0:
        raise ValueError(f"invalid nvars: {nvars!r}")
    if not isinstance(clauses, list):
        raise TypeError("clauses must be a list")

    with open(cnf_out, "w", encoding="utf-8") as fh:
        fh.write(f"p cnf {nvars} {len(clauses)}\n")
        for cl in clauses:
            if not isinstance(cl, (list, tuple)):
                raise TypeError("clause must be list/tuple of ints")
            parts = []
            for x in cl:
                if not isinstance(x, int) or isinstance(x, bool) or x == 0 or abs(x) > nvars:
                    raise ValueError(f"invalid literal {x!r} for nvars={nvars}")
                parts.append(str(x))
            fh.write(" ".join(parts) + " 0\n")

    with open(meta_out, "wb") as mf:
        pickle.dump(meta, mf, protocol=pickle.HIGHEST_PROTOCOL)

    print(json.dumps({"nvars": nvars, "nclauses": len(clauses)}))
    return 0


def cmd_decode(enc_type: str, fam_name: str, enc_path: str, inst_path: str, meta_in: str, model_in: str, witness_out: str) -> int:
    inst = json.loads(pathlib.Path(inst_path).read_text(encoding="utf-8"))
    with open(meta_in, "rb") as mf:
        meta = pickle.load(mf)
    model_lits = json.loads(pathlib.Path(model_in).read_text(encoding="utf-8"))
    _, decode_fn = _load_fns(enc_type, fam_name, enc_path)
    witness = decode_fn(model_lits, inst, meta)
    pathlib.Path(witness_out).write_text(json.dumps(witness), encoding="utf-8")
    return 0


def main() -> int:
    mode = sys.argv[1]
    if mode == "encode":
        return cmd_encode(*sys.argv[2:8])
    if mode == "decode":
        return cmd_decode(*sys.argv[2:9])
    print(f"unknown mode: {mode}", file=sys.stderr)
    return 2


if __name__ == "__main__":
    sys.exit(main())
