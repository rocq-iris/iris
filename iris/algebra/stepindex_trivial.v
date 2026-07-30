From iris.algebra Require Import stepindex.

(** * Trivial step-indexing: [sidx] instance for [unit] *)
(** This file provides an instantiation of the [sidx] step-index type for [unit],
called [unitSI], which is the step-index type used to effectively remove
step-indexing. When using this step-index type, the later modality becomes
trivial ([▷ P ⊣⊢ True]) and we get the existential property [exist_soundness].

Side-effect: every development importing this file will automatically use
trivial step indexing due to the declared instances and canonical structures
for [sidx]. *)

Definition unit_sidx_lt (x y : unit) := False.
Definition unit_sidx_le (x y : unit) := True.

Lemma unit_sidx_mixin : SIdx.Mixin unit_sidx_lt unit_sidx_le ().
Proof.
  constructor.
  - intros [] [] [] [].
  - constructor=> -[] [].
  - intros [] []; auto.
  - intros [] []; naive_solver.
  - intros [] [].
  - intros []; auto.
Qed.

(** This declares the globally used index type to be [unitSI]. All following
lemmas are implicitly specialized to [unitSI]! *)
Canonical Structure unitSI : sidx := SIdx unit unit_sidx_mixin.
Global Existing Instance unitSI | 0.

Global Instance unit_sidx_trivial : SIdx.Trivial unitSI.
Proof. by intros []. Qed.
