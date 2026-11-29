From iris.algebra Require Export ofe.
From iris.bi Require Export notation.

(* We enable primitive projections in this file to improve the performance of the Iris proofmode:
    primitive projections for the bi-records makes the proofmode faster.
*)
Local Set Primitive Projections.

Section bi_mixin.
  Context {SI : sidx} {PROP : Type} `{!Dist PROP, !Equiv PROP}.
  Context (bi_entails : PROP → PROP → Prop).
  Context (bi_emp : PROP).
  Context (bi_pure : Prop → PROP).
  Context (bi_and : PROP → PROP → PROP).
  Context (bi_or : PROP → PROP → PROP).
  Context (bi_impl : PROP → PROP → PROP).
  Context (bi_forall : ∀ A, (A → PROP) → PROP).
  Context (bi_exist : ∀ A, (A → PROP) → PROP).
  Context (bi_sep : PROP → PROP → PROP).
  Context (bi_wand : PROP → PROP → PROP).

  Bind Scope bi_scope with PROP.
  Local Infix "⊢" := bi_entails.
  Local Notation "'emp'" := bi_emp : bi_scope.
  Local Notation "'True'" := (bi_pure True) : bi_scope.
  Local Notation "'False'" := (bi_pure False) : bi_scope.
  Local Notation "'⌜' φ '⌝'" := (bi_pure φ%type%stdpp) : bi_scope.
  Local Infix "∧" := bi_and : bi_scope.
  Local Infix "∨" := bi_or : bi_scope.
  Local Infix "→" := bi_impl : bi_scope.
  Local Notation "∀ x .. y , P" :=
    (bi_forall _ (λ x, .. (bi_forall _ (λ y, P%I)) ..)) : bi_scope.
  Local Notation "∃ x .. y , P" :=
    (bi_exist _ (λ x, .. (bi_exist _ (λ y, P%I)) ..)) : bi_scope.
  Local Infix "∗" := bi_sep : bi_scope.
  Local Infix "-∗" := bi_wand : bi_scope.

  (** * Axioms for a general BI (logic of bunched implications) *)

  (** The following axioms are satisifed by both affine and linear BIs, and BIs
  that combine both kinds of resources. In particular, we have an "ordered RA"
  model satisfying all these axioms. For this model, we extend RAs with an
  arbitrary partial order, and up-close resources wrt. that order (instead of
  extension order).  We demand composition to be monotone wrt. the order: [x1 ≼
  x2 → x1 ⋅ y ≼ x2 ⋅ y].  We define [emp := λ r, ε ≼ r]; persistently is still
  defined with the core: [persistently P := λ r, P (core r)].  This is uplcosed
  because the core is monotone.  *)

  Record BiMixin := {
    bi_mixin_entails_po : PreOrder bi_entails;
    bi_mixin_equiv_entails P Q : (P ≡ Q) ↔ (P ⊢ Q) ∧ (Q ⊢ P);

    (** Non-expansiveness *)
    bi_mixin_pure_ne n : Proper (iff ==> dist n) bi_pure;
    bi_mixin_and_ne : NonExpansive2 bi_and;
    bi_mixin_or_ne : NonExpansive2 bi_or;
    bi_mixin_impl_ne : NonExpansive2 bi_impl;
    bi_mixin_forall_ne A n :
      Proper (pointwise_relation _ (dist n) ==> dist n) (bi_forall A);
    bi_mixin_exist_ne A n :
      Proper (pointwise_relation _ (dist n) ==> dist n) (bi_exist A);
    bi_mixin_sep_ne : NonExpansive2 bi_sep;
    bi_mixin_wand_ne : NonExpansive2 bi_wand;

    (** Higher-order logic *)
    bi_mixin_pure_intro (φ : Prop) P : φ → P ⊢ ⌜ φ ⌝;
    bi_mixin_pure_elim' (φ : Prop) P : (φ → True ⊢ P) → ⌜ φ ⌝ ⊢ P;

    bi_mixin_and_elim_l P Q : P ∧ Q ⊢ P;
    bi_mixin_and_elim_r P Q : P ∧ Q ⊢ Q;
    bi_mixin_and_intro P Q R : (P ⊢ Q) → (P ⊢ R) → P ⊢ Q ∧ R;

    bi_mixin_or_intro_l P Q : P ⊢ P ∨ Q;
    bi_mixin_or_intro_r P Q : Q ⊢ P ∨ Q;
    bi_mixin_or_elim P Q R : (P ⊢ R) → (Q ⊢ R) → P ∨ Q ⊢ R;

    bi_mixin_impl_intro_r P Q R : (P ∧ Q ⊢ R) → P ⊢ Q → R;
    bi_mixin_impl_elim_l' P Q R : (P ⊢ Q → R) → P ∧ Q ⊢ R;

    bi_mixin_forall_intro {A} P (Ψ : A → PROP) : (∀ a, P ⊢ Ψ a) → P ⊢ ∀ a, Ψ a;
    bi_mixin_forall_elim {A} {Ψ : A → PROP} a : (∀ a, Ψ a) ⊢ Ψ a;

    bi_mixin_exist_intro {A} {Ψ : A → PROP} a : Ψ a ⊢ ∃ a, Ψ a;
    bi_mixin_exist_elim {A} (Φ : A → PROP) Q : (∀ a, Φ a ⊢ Q) → (∃ a, Φ a) ⊢ Q;

    (** BI connectives *)
    bi_mixin_sep_mono P P' Q Q' : (P ⊢ Q) → (P' ⊢ Q') → P ∗ P' ⊢ Q ∗ Q';
    bi_mixin_emp_sep_1 P : P ⊢ emp ∗ P;
    bi_mixin_emp_sep_2 P : emp ∗ P ⊢ P;
    bi_mixin_sep_comm' P Q : P ∗ Q ⊢ Q ∗ P;
    bi_mixin_sep_assoc' P Q R : (P ∗ Q) ∗ R ⊢ P ∗ (Q ∗ R);
    bi_mixin_wand_intro_r P Q R : (P ∗ Q ⊢ R) → P ⊢ Q -∗ R;
    bi_mixin_wand_elim_l' P Q R : (P ⊢ Q -∗ R) → P ∗ Q ⊢ R;
  }.

  (** We require any BI to have a persistence modality that carves out the
  intuitionistic fragment of the separation logic. For logics such as Iris,
  the persistence modality has a non-trivial definition (involving the [core] of
  the camera). It is not clear whether a trivial definition exists: while
  [<pers> P := False] comes close, it does not satisfy [later_persistently_1].

  However, for some simpler discrete BIs the persistence modality
  can be defined as:

    <pers> P := ⌜ emp ⊢ P ⌝

  That is, [P] holds persistently if it holds without resources.

  The nesting of the entailment below the pure embedding ⌜ ⌝ only works for
  discrete BIs: Non-expansiveness of [<pers>] relies on [dist] ignoring the
  step-index.

  This construction is formalized by the smart constructor
  [bi_persistently_mixin_discrete] for [BiPersistentlyMixin]. See
  [tests/heapprop] and [tests/heapprop_affine] for examples of how to use this
  smart constructor. *)

  Context (bi_persistently : PROP → PROP).
  Local Notation "'<pers>' P" := (bi_persistently P) : bi_scope.

  Record BiPersistentlyMixin := {
    bi_mixin_persistently_ne : NonExpansive bi_persistently;

    (* In the ordered RA model: Holds without further assumptions. *)
    bi_mixin_persistently_mono P Q : (P ⊢ Q) → <pers> P ⊢ <pers> Q;
    (* In the ordered RA model: `core` is idempotent *)
    bi_mixin_persistently_idemp_2 P : <pers> P ⊢ <pers> <pers> P;

    (* In the ordered RA model: [ε ≼ core x]. *)
    bi_mixin_persistently_emp_2 : emp ⊢ <pers> emp;

    (* The modality commutes with finite conjunction. The null-ary case,
    [persistently_True : True ⊢ <pers> True], is derivable from the other laws.
    Note that we do not require the modality to commute with disjunctions,
    because such a law does not hold in temporal logics. The file [extensions]
    contains classes for commuting with infinite conjunctions (∀) and
    disjunctions (∃). *)
    bi_mixin_persistently_and_2 (P Q : PROP) :
      (<pers> P) ∧ (<pers> Q) ⊢ <pers> (P ∧ Q);

    (* In the ordered RA model: [core x ≼ core (x ⋅ y)]. *)
    bi_mixin_persistently_absorbing P Q : <pers> P ∗ Q ⊢ <pers> P;
    (* In the ordered RA model: [x ⋅ core x = x]. *)
    bi_mixin_persistently_and_sep_elim P Q : <pers> P ∧ Q ⊢ P ∗ Q;
  }.

  Lemma bi_persistently_mixin_discrete :
    (∀ n (P Q : PROP), P ≡{n}≡ Q → P ≡ Q) →
    (∀ P : PROP, (<pers> P)%I = ⌜ emp ⊢ P ⌝%I) →
    BiMixin →
    BiPersistentlyMixin.
  Proof.
    intros Hdiscrete Hpers Hbi. pose proof (bi_mixin_entails_po Hbi).
    split.
    - (* [NonExpansive bi_persistently] *)
      intros n P Q [HPQ HQP]%Hdiscrete%(bi_mixin_equiv_entails Hbi).
      rewrite !Hpers. apply (bi_mixin_pure_ne Hbi). split=> ?; by etrans.
    - (*[(P ⊢ Q) → <pers> P ⊢ <pers> Q] *)
      intros P Q HPQ. rewrite !Hpers. apply (bi_mixin_pure_elim' Hbi)=> ?.
      apply (bi_mixin_pure_intro Hbi). by trans P.
    - (* [<pers> P ⊢ <pers> <pers> P] *)
      intros P. rewrite !Hpers. apply (bi_mixin_pure_elim' Hbi)=> ?.
      by do 2 apply (bi_mixin_pure_intro Hbi).
    - (* [emp ⊢ <pers> emp] *)
      rewrite Hpers. by apply (bi_mixin_pure_intro Hbi).
    - (* [<pers> P ∧ <pers> Q ⊢ <pers> (P ∧ Q)] *)
      intros P Q. rewrite !Hpers.
      apply (bi_mixin_impl_elim_l' Hbi). apply (bi_mixin_pure_elim' Hbi)=> ?.
      apply (bi_mixin_impl_intro_r Hbi).
      etrans; [apply (bi_mixin_and_elim_r Hbi)|].
      apply (bi_mixin_pure_elim' Hbi)=> ?.
      apply (bi_mixin_pure_intro Hbi). by apply (bi_mixin_and_intro Hbi).
    - (* [<pers> P ∗ Q ⊢ <pers> P] *)
      intros P Q. rewrite !Hpers.
      apply (bi_mixin_wand_elim_l' Hbi). apply (bi_mixin_pure_elim' Hbi)=> ?.
      apply (bi_mixin_wand_intro_r Hbi). by apply (bi_mixin_pure_intro Hbi).
    - (* [<pers> P ∧ Q ⊢ P ∗ Q] *)
      intros P Q. rewrite !Hpers.
      apply (bi_mixin_impl_elim_l' Hbi). apply (bi_mixin_pure_elim' Hbi)=> ?.
      apply (bi_mixin_impl_intro_r Hbi).
      etrans; [apply (bi_mixin_and_elim_r Hbi)|].
      etrans; [apply (bi_mixin_emp_sep_1 Hbi)|].
      by apply (bi_mixin_sep_mono Hbi).
  Qed.

  (** We equip any BI with a later modality. This avoids an additional layer in
  the BI hierarchy and improves performance significantly (see Iris issue #303).

  For non step-indexed BIs one can simply get a "free" instance of [BiLaterMixin]
  using the smart constructor [bi_later_mixin_True] below, which defines [▷ P] as
  just [True].

  For step-indexed BIs, in addition to [BiLaterMixin], one should prove an
  instance of the class [Sbi PROP], [BiLaterContractive PROP] or [BiLöb PROP].
  (Note that there is an instance [Sbi PROP → BiLaterContractive PROP] in
  [internal_eq], and an instance [BiLaterContractive PROP → BiLöb PROP] in
  [derived_laws_later].) *)
  Context (bi_later : PROP → PROP).
  Local Notation "▷ P" := (bi_later P) : bi_scope.
  (** As we are defining *BI* here, we cannot use the derived modalities from
  [derived_connectives] yet. We thus define temporary notations for just this
  file. Laws that use these temporary notations are marked [_internal]. *)
  Local Notation "◇ P" := (▷ False ∨ P)%I : bi_scope.
  Local Notation "<only0> P" := (▷ False → P)%I : bi_scope.

  Record BiLaterMixin := {
    bi_mixin_later_ne : NonExpansive bi_later;

    bi_mixin_later_mono P Q : (P ⊢ Q) → ▷ P ⊢ ▷ Q;
    bi_mixin_later_intro P : P ⊢ ▷ P;

    bi_mixin_later_forall_2 {A} (Φ : A → PROP) : (∀ a, ▷ Φ a) ⊢ ▷ ∀ a, Φ a;
    (** The commuting law for later [▷] with existentials [∃] only holds for
    finite step-indexing, it is inconsistent in a transfinite setting. This
    law is thus conditionally available for [SIdx.Finite SI].

    Instead of making this law parametric on the [SIdx.Finite], we could have
    removed the law from the BI interface and used a separate type class (say,
    [BiFinite]). The current approach reduces the number of classes by one, and
    ensures that every finite BI satisfies the commuting laws. The current
    approach also avoids us from having to add both [SIdx.Finite] and [BiFinite]
    to some lemmas.

    When instantiating the interface specifically for a BI with transfinite
    step-indexing (i.e., a BI that is not parametric in [SI]), then the lemma
    [SIdx.limit_finite can be used to derive a contradiction. *)
    (* marked [_internal] because the temporary except-0 notation is used *)
    bi_mixin_later_exist_except_0_internal `{!SIdx.Finite SI} {A} (Φ : A → PROP) :
      (▷ ∃ a, Φ a) ⊢ ◇ (∃ a, ▷ Φ a);
    (** The following law is a variant of the above that also works in a
    transfinite setting. For finite step-indexing, this law is strictly weaker
    than the above, it can be derived via Löb induction as shown by the smart
    constructor below. *)
    (* marked [_internal] because the temporary only-0 notation is used *)
    bi_mixin_only_0_exist_1_internal {A} (Φ : A → PROP) :
      <only0> (∃ a, Φ a) ⊢ ∃ a, <only0> Φ a;

    (** Similarly to the commuting rule for later [▷] with existentials [∃],
    the version for separating conjunction [∗] is also inconsistent in a
    transfinite setting. *)
    bi_mixin_later_sep_1 `{!SIdx.Finite SI} P Q : ▷ (P ∗ Q) ⊢ ▷ P ∗ ▷ Q;
    bi_mixin_later_sep_2 P Q : ▷ P ∗ ▷ Q ⊢ ▷ (P ∗ Q);
    (** And a similar weaker version that holds in a transfinite setting, and is
    derivable from the above for finite step-indexing. *)
    (* marked [_internal] because the temporary only-0 notation is used *)
    bi_mixin_only_0_sep_1_internal P Q :
      <only0> (P ∗ Q) ⊢ <only0> P ∗ <only0> Q;

    bi_mixin_later_persistently_1 P : ▷ <pers> P ⊢ <pers> ▷ P;
    bi_mixin_later_persistently_2 P : <pers> ▷ P ⊢ ▷ <pers> P;

    (** This law expands to [▷ P ⊢ ▷ False ∨ (▷ False → P)].
       In a step-index model, this law allows case distinctions on whether
       the step-index is 0 (expressed as [▷ False] in the logic):
       * If it is 0, the left side is true, and we know nothing about [P].
         Hence the "except-0" modality [◇].
       * If not, then it is [S n] for some [n], and [P] holds at [n]. By down-
         closure, it also holds at [0]. Thus, we get to use [P], but only if
         the step-index is 0 ([▷ False] is true).
         Hence the "only-0" modality [<only0>]. *)
    (* marked [_internal] because the temporary only-0 notation is used *)
    bi_mixin_later_except_0_only_0_internal P : ▷ P ⊢ ◇ <only0> P;
  }.

  (** We provide smart constructors for BIs with finite step-indexing, i.e, BIs
  where the commuting laws of later [▷] with existentials [∃] and separating
  conjunction [∗] hold without [SIdx.Finite SI] condition. The unconditional
  versions of these rules imply that step-indexing is finite, and allow us to
  derive the [<only0>] laws from these commuting laws, using:

  - Löb induction, [bi_later_mixin_sidx_finite_löb]
  - Contractiveness of later, [bi_later_mixin_sidx_finite_contractive] *)
  Lemma bi_later_mixin_sidx_finite_löb
      (later_ne : NonExpansive bi_later)
      (löb : ∀ P, (▷ P ⊢ P) → True ⊢ P)
      (later_mono : ∀ P Q, (P ⊢ Q) → ▷ P ⊢ ▷ Q)
      (later_intro : ∀ P, P ⊢ ▷ P)
      (later_forall_2 : ∀ {A} (Φ : A → PROP), (∀ a, ▷ Φ a) ⊢ ▷ ∀ a, Φ a)
      (later_exist_false : ∀ {A} (Φ : A → PROP), (▷ ∃ a, Φ a) ⊢ ◇ (∃ a, ▷ Φ a))
      (later_sep_1 : ∀ P Q, ▷ (P ∗ Q) ⊢ ▷ P ∗ ▷ Q)
      (later_sep_2 : ∀ P Q, ▷ P ∗ ▷ Q ⊢ ▷ (P ∗ Q))
      (later_persistently_1 : ∀ P, ▷ <pers> P ⊢ <pers> ▷ P)
      (later_persistently_2 : ∀ P, <pers> ▷ P ⊢ ▷ <pers> P)
      (later_false_em : ∀ P, ▷ P ⊢ ◇ <only0> P)
      (bi_mixin : BiMixin) :
    BiLaterMixin.
  Proof.
    pose proof (bi_mixin_entails_po bi_mixin).
    pose proof (and_elim_l := bi_mixin_and_elim_l bi_mixin).
    pose proof (and_elim_r := bi_mixin_and_elim_r bi_mixin).
    pose proof (and_intro := bi_mixin_and_intro bi_mixin).
    pose proof (impl_intro_r := bi_mixin_impl_intro_r bi_mixin).
    pose proof (impl_elim_l' := bi_mixin_impl_elim_l' bi_mixin).
    assert (later_and_2 : ∀ P Q, ▷ P ∧ ▷ Q ⊢ ▷ (P ∧ Q)).
    { intros P Q. trans (▷ ∀ b : bool, if b then P else Q)%I.
      { etrans; [|apply later_forall_2].
        apply (bi_mixin_forall_intro bi_mixin)=> -[]; auto. }
      apply later_mono, and_intro.
      - etrans; [apply (bi_mixin_forall_elim bi_mixin true)|]. done.
      - etrans; [apply (bi_mixin_forall_elim bi_mixin false)|]. done. }
    assert (and_comm : ∀ P Q, P ∧ Q ⊢ Q ∧ P) by auto.
    assert (impl_impl : ∀ P Q, (P → P → Q) ⊢ P → Q).
    { intros P Q. apply impl_intro_r.
      trans ((P → Q) ∧ P)%I; [|by apply bi_mixin_impl_elim_l'].
      apply and_intro; last by auto. by apply impl_elim_l'. }
    split; auto.
    - (* <only0> (∃ a, Φ a) ⊢ ∃ a, <only0> Φ a *)
      intros A Φ. trans (True ∧ <only0> ∃ a, Φ a)%I.
      { apply and_intro; [|done]. by apply (bi_mixin_pure_intro bi_mixin). }
      apply impl_elim_l', löb, impl_intro_r.
      trans (▷ (∃ a, <only0> Φ a) ∧ <only0> (∃ a, Φ a))%I.
      { apply and_intro, and_elim_r.
        trans (▷ (<only0> (∃ a, Φ a) → ∃ a, <only0> Φ a) ∧ ▷ <only0> ∃ a, Φ a)%I.
        { apply and_intro; [by auto|]. etrans; [apply and_elim_r|]. auto. }
        etrans; [apply later_and_2|]. by apply later_mono, impl_elim_l'. }
      apply impl_elim_l'.
      etrans; [apply later_exist_false|]; simpl. apply (bi_mixin_or_elim bi_mixin).
      { apply impl_intro_r. etrans; [apply and_comm|].
        etrans; [by apply impl_elim_l'|].
        eapply (bi_mixin_exist_elim bi_mixin)=> a.
        etrans; [|apply (bi_mixin_exist_intro bi_mixin a)]; simpl.
        apply impl_intro_r. auto. }
      apply (bi_mixin_exist_elim bi_mixin)=> a.
      etrans; [apply later_false_em|]. apply (bi_mixin_or_elim bi_mixin).
      { apply impl_intro_r. etrans; [apply and_comm|].
        etrans; [by apply impl_elim_l'|].
        eapply (bi_mixin_exist_elim bi_mixin)=> a'.
        etrans; [|apply (bi_mixin_exist_intro bi_mixin a')]; simpl.
        apply impl_intro_r. auto. }
      apply impl_intro_r. etrans; [apply and_elim_l|].
      etrans; [|apply (bi_mixin_exist_intro bi_mixin a)]. done.
    - (* <only0> (P ∗ Q) ⊢ <only0> P ∗ <only0> Q *)
      intros P Q. trans (True ∧ <only0> (P ∗ Q))%I.
      { apply and_intro; [|done].
        by apply (bi_mixin_pure_intro bi_mixin). }
      apply impl_elim_l', löb, impl_intro_r.
      trans (▷ (<only0> P ∗ <only0> Q) ∧ <only0> (P ∗ Q))%I.
      { apply and_intro, and_elim_r.
        trans (▷ (<only0> (P ∗ Q) → <only0> P ∗ <only0> Q) ∧ ▷ <only0> (P ∗ Q))%I.
        { apply and_intro; [by auto|]. etrans; [apply and_elim_r|]. auto. }
        etrans; [apply later_and_2|]. apply later_mono.
        by apply impl_elim_l'. }
      apply impl_elim_l'. etrans; [apply later_sep_1|].
      apply (bi_mixin_wand_elim_l' bi_mixin).
      etrans; [apply later_false_em|]. apply (bi_mixin_or_elim bi_mixin).
      { apply (bi_mixin_wand_intro_r bi_mixin), impl_intro_r.
        trans (▷ False ∧ <only0> (P ∗ Q))%I.
        { apply and_intro, and_elim_r. etrans; [apply and_elim_l|].
          etrans; [apply later_sep_2|]. apply later_mono.
          apply (bi_mixin_wand_elim_l' bi_mixin).
          by apply (bi_mixin_pure_elim' bi_mixin). }
        etrans; [apply and_comm|]. etrans; [by apply impl_elim_l'|].
        apply (bi_mixin_sep_mono bi_mixin); apply impl_intro_r; auto. }
      apply (bi_mixin_wand_intro_r bi_mixin).
      etrans; [apply (bi_mixin_sep_comm' bi_mixin)|].
      apply (bi_mixin_wand_elim_l' bi_mixin).
      etrans; [apply later_false_em|]. apply (bi_mixin_or_elim bi_mixin).
      { apply (bi_mixin_wand_intro_r bi_mixin), impl_intro_r.
        trans (▷ False ∧ <only0> (P ∗ Q))%I.
        { apply and_intro, and_elim_r. etrans; [apply and_elim_l|].
          etrans; [apply (bi_mixin_sep_mono bi_mixin); [done|apply later_intro]|].
          etrans; [apply later_sep_2|]. apply later_mono.
          apply (bi_mixin_wand_elim_l' bi_mixin).
          by apply (bi_mixin_pure_elim' bi_mixin). }
        etrans; [apply and_comm|]. etrans; [by apply impl_elim_l'|].
        apply (bi_mixin_sep_mono bi_mixin); apply impl_intro_r; auto. }
      apply (bi_mixin_wand_intro_r bi_mixin), impl_intro_r.
      etrans; [apply and_elim_l|].
      etrans; [apply (bi_mixin_sep_comm' bi_mixin)|].
      by apply (bi_mixin_sep_mono bi_mixin).
  Qed.

  Lemma bi_later_mixin_sidx_finite_contractive
      (later_contractive : Contractive bi_later)
      (later_mono : ∀ P Q, (P ⊢ Q) → ▷ P ⊢ ▷ Q)
      (later_intro : ∀ P, P ⊢ ▷ P)
      (later_forall_2 : ∀ {A} (Φ : A → PROP), (∀ a, ▷ Φ a) ⊢ ▷ ∀ a, Φ a)
      (later_exist_false : ∀ {A} (Φ : A → PROP), (▷ ∃ a, Φ a) ⊢ ◇ (∃ a, ▷ Φ a))
      (later_sep_1 : ∀ P Q, ▷ (P ∗ Q) ⊢ ▷ P ∗ ▷ Q)
      (later_sep_2 : ∀ P Q, ▷ P ∗ ▷ Q ⊢ ▷ (P ∗ Q))
      (later_persistently_1 : ∀ P, ▷ <pers> P ⊢ <pers> ▷ P)
      (later_persistently_2 : ∀ P, <pers> ▷ P ⊢ ▷ <pers> P)
      (later_false_em : ∀ P, ▷ P ⊢ ◇ <only0> P)
      (bi_ofe_mixin : OfeMixin PROP)
      (bi_cofe : Cofe (Ofe PROP bi_ofe_mixin))
      (bi_mixin : BiMixin) :
    BiLaterMixin.
  Proof.
    set (PROPO := Ofe PROP bi_ofe_mixin) in *.
    assert (Inhabited PROP) by (constructor; exact True%I).
    pose proof (bi_mixin_entails_po bi_mixin).
    pose proof (and_elim_r := bi_mixin_and_elim_r bi_mixin).
    pose proof (and_intro := bi_mixin_and_intro bi_mixin).
    pose proof (impl_intro_r := bi_mixin_impl_intro_r bi_mixin).
    pose proof (impl_elim_l' := bi_mixin_impl_elim_l' bi_mixin).
    apply bi_later_mixin_sidx_finite_löb; [| |done..].
    (* Adapted from [later_contractive_bi_löb] in [derived_laws_later], but
    more manual because we don't have generalized rewriting and the derived
    laws yet... *)
    { by apply (@contractive_ne _ PROPO PROPO). }
    intros P HP.
    pose (flöb_pre (Q : PROPO) := (▷ Q → P)%I).
    assert (Contractive flöb_pre).
    { intros n Q1 Q2 ?.
      apply (bi_mixin_impl_ne bi_mixin), (reflexivity (A:=PROPO)).
      by apply later_contractive. }
    set (Q := fixpoint flöb_pre).
    assert (Q ≡ (▷ Q → P))%I as [HQ1 HQ2]%(bi_mixin_equiv_entails bi_mixin)
      by (exact: fixpoint_unfold).
    assert (▷ Q ⊢ P) as HQP.
    { etrans; [|apply HP]. apply later_mono.
      trans (Q ∧ ▷ Q)%I; [by apply and_intro, later_intro|].
      by apply impl_elim_l'. }
    etrans; [|apply HQP]. etrans; [|apply later_intro]. etrans; [|apply HQ2].
    apply impl_intro_r. by etrans; [apply and_elim_r|].
  Qed.

  (** Defining [▷ P := True] is the "canonical" choice in a non-step indexed
  setting. Normally, one would define [▷ P := λ n, ∀ n', n' < n → P n']. By
  using the unit type for step-indexes, the only choice of the strict order [<]
  is [False]. Hence [▷ P] becomes [True]. *)
  Lemma bi_later_mixin_True :
    (∀ n, Reflexive (≡{n}@{PROP}≡)) →
    (∀ (P : PROP), (▷ P)%I = True%I) →
    BiMixin →
    BiPersistentlyMixin →
    BiLaterMixin.
  Proof.
    intros ? Hlater Hbi Hbip.
    pose proof (bi_mixin_entails_po Hbi).
    assert (True ⊢ <pers> True).
    { trans (<pers> emp)%I; last first.
      { by apply (bi_mixin_persistently_mono Hbip), (bi_mixin_pure_intro Hbi). }
      etrans; [apply (bi_mixin_emp_sep_1 Hbi True)|].
      etrans; [|apply (bi_mixin_persistently_absorbing Hbip)].
      apply (bi_mixin_sep_mono Hbi); [|done].
      apply (bi_mixin_persistently_emp_2 Hbip). }
    split; repeat intro; rewrite ?Hlater; try by apply (bi_mixin_pure_intro Hbi).
    - done.
    - apply (bi_mixin_or_intro_l Hbi).
    - etrans; [eapply (bi_mixin_and_intro Hbi _ _ True);
        [done|by apply (bi_mixin_pure_intro Hbi)]|].
      etrans; [by apply (bi_mixin_impl_elim_l' Hbi)|].
      apply (bi_mixin_exist_elim Hbi)=> x.
      etrans; [|by apply (bi_mixin_exist_intro Hbi x)]; simpl.
      apply (bi_mixin_impl_intro_r Hbi), (bi_mixin_and_elim_l Hbi).
    - etrans; [|apply (bi_mixin_persistently_and_sep_elim Hbip)].
      by apply (bi_mixin_and_intro Hbi).
    - etrans; [eapply (bi_mixin_and_intro Hbi _ _ True);
        [done|by apply (bi_mixin_pure_intro Hbi)]|].
      etrans; [by apply (bi_mixin_impl_elim_l' Hbi)|].
      apply (bi_mixin_sep_mono Hbi);
        apply (bi_mixin_impl_intro_r Hbi), (bi_mixin_and_elim_l Hbi).
    - done.
    - apply (bi_mixin_or_intro_l Hbi).
  Qed.
End bi_mixin.

Module Import universes.
  (** The universe of the logic (PROP). *)
  Universe Logic.
  (** The universe of quantifiers in the logic. *)
  Universe Quant.
End universes.

Structure bi {SI : sidx} := Bi {
  bi_car :> Type@{Logic};
  bi_dist : Dist bi_car;
  bi_equiv : Equiv bi_car;
  bi_entails : bi_car → bi_car → Prop;
  bi_emp : bi_car;
  bi_pure : Prop → bi_car;
  bi_and : bi_car → bi_car → bi_car;
  bi_or : bi_car → bi_car → bi_car;
  bi_impl : bi_car → bi_car → bi_car;
  bi_forall : ∀ A : Type@{Quant}, (A → bi_car) → bi_car;
  bi_exist : ∀ A : Type@{Quant}, (A → bi_car) → bi_car;
  bi_sep : bi_car → bi_car → bi_car;
  bi_wand : bi_car → bi_car → bi_car;
  bi_persistently : bi_car → bi_car;
  bi_later : bi_car → bi_car;
  bi_ofe_mixin : OfeMixin bi_car;
  bi_cofe_aux : Cofe (Ofe bi_car bi_ofe_mixin);
  bi_bi_mixin : BiMixin bi_entails bi_emp bi_pure bi_and bi_or bi_impl bi_forall
                        bi_exist bi_sep bi_wand;
  bi_bi_persistently_mixin :
    BiPersistentlyMixin bi_entails bi_emp bi_and bi_sep bi_persistently;
  bi_bi_later_mixin : BiLaterMixin bi_entails bi_pure bi_or bi_impl
                                   bi_forall bi_exist bi_sep bi_persistently bi_later;
}.
Bind Scope bi_scope with bi_car.

Coercion bi_ofeO {SI : sidx} (PROP : bi) : ofe := Ofe PROP (bi_ofe_mixin PROP).
Canonical Structure bi_ofeO.

(** The projection [bi_cofe_aux] is not registered as an instance because it has
the wrong type. Its result type is unfolded, i.e., [Cofe (Ofe PROP ...)], and
thus should never be used. The instance [bi_cofe] has the proper result type
[Cofe (bi_ofeO PROP)]. *)
Global Instance bi_cofe {SI : sidx} (PROP : bi) : Cofe PROP := bi_cofe_aux PROP.

Global Instance: Params (@bi_entails) 2 := {}.
Global Instance: Params (@bi_emp) 2 := {}.
Global Instance: Params (@bi_pure) 2 := {}.
Global Instance: Params (@bi_and) 2 := {}.
Global Instance: Params (@bi_or) 2 := {}.
Global Instance: Params (@bi_impl) 2 := {}.
Global Instance: Params (@bi_forall) 3 := {}.
Global Instance: Params (@bi_exist) 3 := {}.
Global Instance: Params (@bi_sep) 2 := {}.
Global Instance: Params (@bi_wand) 2 := {}.
Global Instance: Params (@bi_persistently) 2 := {}.
Global Instance: Params (@bi_later) 2  := {}.

Global Arguments bi_car : simpl never.
Global Arguments bi_dist : simpl never.
Global Arguments bi_equiv : simpl never.
Global Arguments bi_entails {SI PROP} _ _ : simpl never, rename.
Global Arguments bi_emp {SI PROP} : simpl never, rename.
Global Arguments bi_pure {SI PROP} _%_stdpp : simpl never, rename.
Global Arguments bi_and {SI PROP} _ _ : simpl never, rename.
Global Arguments bi_or {SI PROP} _ _ : simpl never, rename.
Global Arguments bi_impl {SI PROP} _ _ : simpl never, rename.
Global Arguments bi_forall {SI PROP _} _%_I : simpl never, rename.
Global Arguments bi_exist {SI PROP _} _%_I : simpl never, rename.
Global Arguments bi_sep {SI PROP} _ _ : simpl never, rename.
Global Arguments bi_wand {SI PROP} _ _ : simpl never, rename.
Global Arguments bi_persistently {SI PROP} _ : simpl never, rename.
Global Arguments bi_later {SI PROP} _ : simpl never, rename.

Global Hint Extern 0 (bi_entails _ _) => reflexivity : core.
(** We set this rewrite relation's cost above the stdlib's
  ([impl], [iff], [eq], ...) and [≡] but below [⊑].
  [eq] (at 100) < [≡] (at 150) < [bi_entails _] (at 170) < [⊑] (at 200)
*)
Global Instance bi_rewrite_relation {SI : sidx} (PROP : bi) :
  RewriteRelation (@bi_entails _ PROP) | 170 := {}.
Global Instance bi_inhabited {SI : sidx} {PROP : bi} : Inhabited PROP :=
  populate (bi_pure True).

Notation "'emp'" := (bi_emp) : bi_scope.
Notation "'⌜' φ '⌝'" := (bi_pure φ%type%stdpp) : bi_scope.
Notation "'True'" := (bi_pure True) : bi_scope.
Notation "'False'" := (bi_pure False) : bi_scope.
Infix "∧" := bi_and : bi_scope.
Notation "(∧)" := bi_and (only parsing) : bi_scope.
Infix "∨" := bi_or : bi_scope.
Notation "(∨)" := bi_or (only parsing) : bi_scope.
Infix "→" := bi_impl : bi_scope.
Notation "¬ P" := (P → False)%I : bi_scope.
Infix "∗" := bi_sep : bi_scope.
Notation "(∗)" := bi_sep (only parsing) : bi_scope.
Notation "P -∗ Q" := (bi_wand P Q) : bi_scope.
Notation "∀ x .. y , P" :=
  (bi_forall (λ x, .. (bi_forall (λ y, P%I)) ..)) : bi_scope.
Notation "∃ x .. y , P" :=
  (bi_exist (λ x, .. (bi_exist (λ y, P%I)) ..)) : bi_scope.
Notation "'<pers>' P" := (bi_persistently P) : bi_scope.

Notation "▷ P" := (bi_later P) : bi_scope.

Notation "P ⊢ Q" := (bi_entails P%I Q%I) : stdpp_scope.
Notation "P '⊢@{' PROP } Q" := (bi_entails (PROP:=PROP) P%I Q%I) (only parsing) : stdpp_scope.
Notation "(⊢)" := bi_entails (only parsing) : stdpp_scope.
Notation "'(⊢@{' PROP } )" := (bi_entails (PROP:=PROP)) (only parsing) : stdpp_scope.

Notation "P ⊣⊢ Q" := (equiv (A:=bi_car _) P%I Q%I) : stdpp_scope.
Notation "P '⊣⊢@{' PROP } Q" := (equiv (A:=bi_car PROP) P%I Q%I) (only parsing) : stdpp_scope.
Notation "(⊣⊢)" := (equiv (A:=bi_car _)) (only parsing) : stdpp_scope.
Notation "'(⊣⊢@{' PROP } )" := (equiv (A:=bi_car PROP)) (only parsing) : stdpp_scope.
Notation "( P ⊣⊢.)" := (equiv (A:=bi_car _) P) (only parsing) : stdpp_scope.
Notation "(.⊣⊢ Q )" := (λ P, P ≡@{bi_car _} Q) (only parsing) : stdpp_scope.

Definition bi_emp_valid {SI : sidx} {PROP : bi} (P : PROP) : Prop := emp ⊢ P.

Global Arguments bi_emp_valid {_ _} _%_I : simpl never.
Global Typeclasses Opaque bi_emp_valid.

Notation "⊢ Q" := (bi_emp_valid Q%I) : stdpp_scope.
Notation "'⊢@{' PROP } Q" := (bi_emp_valid (PROP:=PROP) Q%I) (only parsing) : stdpp_scope.
(** Work around parsing issues: see [notation.v] for details. *)
Notation "'(⊢@{' PROP } Q )" := (bi_emp_valid (PROP:=PROP) Q%I) (only parsing) : stdpp_scope.
Notation "(.⊢ Q )" := (λ P, P ⊢ Q) (only parsing) : stdpp_scope.
Notation "( P ⊢.)" := (bi_entails P) (only parsing) : stdpp_scope.

Notation "P -∗ Q" := (⊢ P -∗ Q) : stdpp_scope.

Module bi.
Section bi_laws.
Context {SI : sidx} {PROP : bi}.
Implicit Types φ : Prop.
Implicit Types P Q R : PROP.
Implicit Types A : Type.

(* About the entailment *)
Global Instance entails_po : PreOrder (@bi_entails _ PROP).
Proof. eapply bi_mixin_entails_po, bi_bi_mixin. Qed.
Lemma equiv_entails P Q : P ≡ Q ↔ (P ⊢ Q) ∧ (Q ⊢ P).
Proof. eapply bi_mixin_equiv_entails, bi_bi_mixin. Qed.

(* Non-expansiveness *)
Global Instance pure_ne n : Proper (iff ==> dist n) (@bi_pure _ PROP).
Proof. eapply bi_mixin_pure_ne, bi_bi_mixin. Qed.
Global Instance and_ne : NonExpansive2 (@bi_and _ PROP).
Proof. eapply bi_mixin_and_ne, bi_bi_mixin. Qed.
Global Instance or_ne : NonExpansive2 (@bi_or _ PROP).
Proof. eapply bi_mixin_or_ne, bi_bi_mixin. Qed.
Global Instance impl_ne : NonExpansive2 (@bi_impl _ PROP).
Proof. eapply bi_mixin_impl_ne, bi_bi_mixin. Qed.
Global Instance forall_ne A n :
  Proper (pointwise_relation _ (dist n) ==> dist n) (@bi_forall _ PROP A).
Proof. eapply bi_mixin_forall_ne, bi_bi_mixin. Qed.
Global Instance exist_ne A n :
  Proper (pointwise_relation _ (dist n) ==> dist n) (@bi_exist _ PROP A).
Proof. eapply bi_mixin_exist_ne, bi_bi_mixin. Qed.
Global Instance sep_ne : NonExpansive2 (@bi_sep _ PROP).
Proof. eapply bi_mixin_sep_ne, bi_bi_mixin. Qed.
Global Instance wand_ne : NonExpansive2 (@bi_wand _ PROP).
Proof. eapply bi_mixin_wand_ne, bi_bi_mixin. Qed.
Global Instance persistently_ne : NonExpansive (@bi_persistently _ PROP).
Proof. eapply bi_mixin_persistently_ne, bi_bi_persistently_mixin. Qed.

(* Higher-order logic *)
Lemma pure_intro (φ : Prop) P : φ → P ⊢ ⌜ φ ⌝.
Proof. eapply bi_mixin_pure_intro, bi_bi_mixin. Qed.
Lemma pure_elim' (φ : Prop) P : (φ → True ⊢ P) → ⌜ φ ⌝ ⊢ P.
Proof. eapply bi_mixin_pure_elim', bi_bi_mixin. Qed.

Lemma and_elim_l P Q : P ∧ Q ⊢ P.
Proof. eapply bi_mixin_and_elim_l, bi_bi_mixin. Qed.
Lemma and_elim_r P Q : P ∧ Q ⊢ Q.
Proof. eapply bi_mixin_and_elim_r, bi_bi_mixin. Qed.
Lemma and_intro P Q R : (P ⊢ Q) → (P ⊢ R) → P ⊢ Q ∧ R.
Proof. eapply bi_mixin_and_intro, bi_bi_mixin. Qed.

Lemma or_intro_l P Q : P ⊢ P ∨ Q.
Proof. eapply bi_mixin_or_intro_l, bi_bi_mixin. Qed.
Lemma or_intro_r P Q : Q ⊢ P ∨ Q.
Proof. eapply bi_mixin_or_intro_r, bi_bi_mixin. Qed.
Lemma or_elim P Q R : (P ⊢ R) → (Q ⊢ R) → P ∨ Q ⊢ R.
Proof. eapply bi_mixin_or_elim, bi_bi_mixin. Qed.

Lemma impl_intro_r P Q R : (P ∧ Q ⊢ R) → P ⊢ Q → R.
Proof. eapply bi_mixin_impl_intro_r, bi_bi_mixin. Qed.
Lemma impl_elim_l' P Q R : (P ⊢ Q → R) → P ∧ Q ⊢ R.
Proof. eapply bi_mixin_impl_elim_l', bi_bi_mixin. Qed.

Lemma forall_intro {A} P (Ψ : A → PROP) : (∀ a, P ⊢ Ψ a) → P ⊢ ∀ a, Ψ a.
Proof. eapply bi_mixin_forall_intro, bi_bi_mixin. Qed.
Lemma forall_elim {A} {Ψ : A → PROP} a : (∀ a, Ψ a) ⊢ Ψ a.
Proof. eapply (bi_mixin_forall_elim bi_entails), bi_bi_mixin. Qed.

Lemma exist_intro {A} {Ψ : A → PROP} a : Ψ a ⊢ ∃ a, Ψ a.
Proof. eapply bi_mixin_exist_intro, bi_bi_mixin. Qed.
Lemma exist_elim {A} (Φ : A → PROP) Q : (∀ a, Φ a ⊢ Q) → (∃ a, Φ a) ⊢ Q.
Proof. eapply bi_mixin_exist_elim, bi_bi_mixin. Qed.

(* BI connectives *)
Lemma sep_mono P P' Q Q' : (P ⊢ Q) → (P' ⊢ Q') → P ∗ P' ⊢ Q ∗ Q'.
Proof. eapply bi_mixin_sep_mono, bi_bi_mixin. Qed.
Lemma emp_sep_1 P : P ⊢ emp ∗ P.
Proof. eapply bi_mixin_emp_sep_1, bi_bi_mixin. Qed.
Lemma emp_sep_2 P : emp ∗ P ⊢ P.
Proof. eapply bi_mixin_emp_sep_2, bi_bi_mixin. Qed.
Lemma sep_comm' P Q : P ∗ Q ⊢ Q ∗ P.
Proof. eapply (bi_mixin_sep_comm' bi_entails), bi_bi_mixin. Qed.
Lemma sep_assoc' P Q R : (P ∗ Q) ∗ R ⊢ P ∗ (Q ∗ R).
Proof. eapply bi_mixin_sep_assoc', bi_bi_mixin. Qed.
Lemma wand_intro_r P Q R : (P ∗ Q ⊢ R) → P ⊢ Q -∗ R.
Proof. eapply bi_mixin_wand_intro_r, bi_bi_mixin. Qed.
Lemma wand_elim_l' P Q R : (P ⊢ Q -∗ R) → P ∗ Q ⊢ R.
Proof. eapply bi_mixin_wand_elim_l', bi_bi_mixin. Qed.

(* Persistently *)
Lemma persistently_mono P Q : (P ⊢ Q) → <pers> P ⊢ <pers> Q.
Proof. eapply bi_mixin_persistently_mono, bi_bi_persistently_mixin. Qed.
Lemma persistently_idemp_2 P : <pers> P ⊢ <pers> <pers> P.
Proof. eapply bi_mixin_persistently_idemp_2, bi_bi_persistently_mixin. Qed.

Lemma persistently_emp_2 : emp ⊢@{PROP} <pers> emp.
Proof. eapply bi_mixin_persistently_emp_2, bi_bi_persistently_mixin. Qed.

Lemma persistently_and_2 (P Q : PROP) :
  ((<pers> P) ∧ (<pers> Q)) ⊢ <pers> (P ∧ Q).
Proof. eapply bi_mixin_persistently_and_2, bi_bi_persistently_mixin. Qed.

Lemma persistently_absorbing P Q : <pers> P ∗ Q ⊢ <pers> P.
Proof.
  eapply (bi_mixin_persistently_absorbing bi_entails), bi_bi_persistently_mixin.
Qed.
Lemma persistently_and_sep_elim P Q : <pers> P ∧ Q ⊢ P ∗ Q.
Proof.
  eapply (bi_mixin_persistently_and_sep_elim bi_entails), bi_bi_persistently_mixin.
Qed.

(* Later *)
(* Temporary [Notation], versions with [Definition] in [derived_laws]. *)
Local Notation "◇ P" := (▷ False ∨ P)%I : bi_scope.
Local Notation "<only0> P" := (▷ False → P)%I : bi_scope.

Global Instance later_ne : NonExpansive (@bi_later _ PROP).
Proof. eapply bi_mixin_later_ne, bi_bi_later_mixin. Qed.

Lemma later_mono P Q : (P ⊢ Q) → ▷ P ⊢ ▷ Q.
Proof. eapply bi_mixin_later_mono, bi_bi_later_mixin. Qed.
Lemma later_intro P : P ⊢ ▷ P.
Proof. eapply bi_mixin_later_intro, bi_bi_later_mixin. Qed.

Lemma later_forall_2 {A} (Φ : A → PROP) : (∀ a, ▷ Φ a) ⊢ ▷ ∀ a, Φ a.
Proof. eapply bi_mixin_later_forall_2, bi_bi_later_mixin. Qed.
(* marked [_internal] because the temporary only-0 notation is used *)
Lemma only_0_exist_1_internal {A} (Φ : A → PROP) :
   <only0> (∃ a, Φ a) ⊢ ∃ a, <only0> Φ a.
Proof. eapply bi_mixin_only_0_exist_1_internal, bi_bi_later_mixin. Qed.
(* marked [_internal] because the temporary except-0 notation is used *)
Lemma later_exist_except_0_internal `{!SIdx.Finite SI} {A} (Φ : A → PROP) :
  (▷ ∃ a, Φ a) ⊢ ◇ (∃ a, ▷ Φ a).
Proof.
  eapply bi_mixin_later_exist_except_0_internal; [apply bi_bi_later_mixin|done].
Qed.

(* marked [_internal] because the temporary only-0 notation is used *)
Lemma only_0_sep_1_internal P Q : <only0> (P ∗ Q) ⊢ <only0> P ∗ <only0> Q.
Proof. eapply bi_mixin_only_0_sep_1_internal, bi_bi_later_mixin. Qed.
Lemma later_sep_1 `{!SIdx.Finite SI} P Q : ▷ (P ∗ Q) ⊢ ▷ P ∗ ▷ Q.
Proof. eapply bi_mixin_later_sep_1; [apply bi_bi_later_mixin|done]. Qed.
Lemma later_sep_2 P Q : ▷ P ∗ ▷ Q ⊢ ▷ (P ∗ Q).
Proof. eapply bi_mixin_later_sep_2, bi_bi_later_mixin. Qed.

Lemma later_persistently_1 P : ▷ <pers> P ⊢ <pers> ▷ P.
Proof. eapply (bi_mixin_later_persistently_1 bi_entails), bi_bi_later_mixin. Qed.
Lemma later_persistently_2 P : <pers> ▷ P ⊢ ▷ <pers> P.
Proof. eapply (bi_mixin_later_persistently_2 bi_entails), bi_bi_later_mixin. Qed.

(* marked [_internal] because the temporary only-0 notation is used *)
Lemma later_except_0_only_0_internal P : ▷ P ⊢ ◇ <only0> P.
Proof. eapply bi_mixin_later_except_0_only_0_internal, bi_bi_later_mixin. Qed.
End bi_laws.
End bi.
