From stdpp Require Import strings.
From iris.algebra Require Import stepindex.

(* Should not print as [SIdx.is_succ'] *)
Check "is_succ_print_test".
Lemma is_succ_print_test {SI : sidx} : SIdx.is_succ 0ᵢ 0ᵢ.
Proof.
  Show.
Abort.
