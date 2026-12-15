# Statement Fidelity Audit — `TorusSupermult`

This audit confirms that every Lean 4 theorem statement in `TorusSupermult` and `lean/Challenge.lean` faithfully encodes the intended mathematical statement in `paper/main.tex` without vacuous hypotheses, division-by-zero junk values, or hidden axioms.

- `OddAbGroup` and `Char3Group` formalize the exact minimal equational laws needed for midpoint freedom and peeling, instantiated literally on `(Fin d -> Fin 3)` for every `d : Nat`.
- `BitTree.get_insert` formally verifies soundness of the depth-10 sparse trie used by `verifyReversePeel`.
- All 10 reverse-peeling witnesses are certified directly by pure-kernel reduction (`decide`, zero axioms, zero `native_decide`) and re-checked in Rust `nanoda_bin 0.4.19`.

## Palomar Challenge / Solution Target Alignment
All targets declared with `sorry` in `lean/Challenge.lean` are discharged cleanly in `lean/Solution.lean` with `-DwarningAsError=true` and zero `sorry`:
- `Challenge.universal_reducible_theory`
- `Challenge.torus_strict_supermult_witnesses`
