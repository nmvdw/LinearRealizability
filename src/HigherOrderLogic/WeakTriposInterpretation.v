(**

 The interpretation of higher-order logic in weak triposes

 We show how to interpret higher-order logic in a weak tripos. Our version of
 higher-order logic has been designed in such a way that the interpretation in
 weak triposes with natural numbers is immediate. The formation rules for types,
 terms, and formulas in our version of higher-order logic are the same as what
 one has in a weak tripos. The same can be said for the provability relation.

 Content
 1. Interpretation of types
 2. Interpretation of terms
 3. Interpretation of formulas
 4. Substitution lemma for formulas
 5. Interpretation of the provability relation

 *)
Require Import UniMath.MoreFoundations.All.
Require Import UniMath.CategoryTheory.Core.Prelude.
Require Import UniMath.CategoryTheory.DisplayedCats.Core.
Require Import UniMath.CategoryTheory.Hyperdoctrines.Hyperdoctrine.
Require Import UniMath.CategoryTheory.Hyperdoctrines.HyperdoctrineNat.
Require Import UniMath.CategoryTheory.Hyperdoctrines.FirstOrderHyperdoctrine.
Require Import UniMath.CategoryTheory.Hyperdoctrines.Tripos.

Require Import HigherOrderLogic.HOL.

Local Open Scope cat.
Local Open Scope hd.
  
Section Interpretation.
  Context {B : UU}
          (H : weak_tripos_with_nats)
          (I : B → ty H).
          
  Let N : first_order_hyperdoctrine_nats H
    := nats_of_weak_tripos_with_nats H.

  (** * 1. Interpretation of types *)
  Definition interpret_ty_weak_tripos
             (A : Ty B)
    : ty H.
  Proof.
    induction A as [ b | | | A IHA | A₁ IHA₁ A₂ IHA₂ ].
    - (* Base *)
      exact (I b).
    - (* 𝟙 *)
      exact 𝟙.
    - (* N *)
      exact N.
    - (* ℙ *)
      exact (ℙ IHA)%weak_tripos.
    - (* ×h *)
      exact (IHA₁ ×h IHA₂).
  Defined.

  (** * 2. Interpretation of terms *)
  Definition interpret_RawTm_weak_tripos
             {Γ A : Ty B}
             (t : RawTm Γ A)
    : tm (interpret_ty_weak_tripos Γ) (interpret_ty_weak_tripos A).
  Proof.
    induction t as [ Γ | A₁ A₂ A₃ t₁ IHt₁ t₂ IHt₂
                   | Γ
                   | Γ A₁ A₂ t₁ IHt₁ t₂ IHt₂ | Γ A₁ A₂ t IHt | Γ A₁ A₂ t IHt
                   | Γ | Γ t IHt ] ;
      simpl.
    - (* Id *)
      exact (tm_var _).
    - (* Subst *)
      exact (IHt₂ [ IHt₁ ]tm).
    - (* TT *)
      exact !!.
    - (* Pair *)
      exact ⟨ IHt₁ , IHt₂ ⟩.
    - (* Pr1 *)
      exact (π₁ IHt).
    - (* Pr2 *)
      exact (π₂ IHt).
    - (* Zero *)
      exact (hd_nats_z N _).
    - (* Succ *)
      exact (hd_nats_s N IHt).
  Defined.

  Proposition interpret_TmEq_weak_tripos
              {Γ A : Ty B}
              {t₁ t₂ : RawTm Γ A}
              (p : TermEq t₁ t₂)
    : interpret_RawTm_weak_tripos t₁ = interpret_RawTm_weak_tripos t₂.
  Proof.
    induction p as [ Γ A t | Γ A t₁ t₂ p IHp | Γ A t₁ t₂ t₃ p IHp q IHq
                   | A₁ A₂ A₃ s₁ s₂ t₁ t₂ p IHp q IHq
                   | Γ A₁ A₂ t₁ t₁' t₂ t₂' p IHp q IHq
                   | Γ A₁ A₂ t₁ t₁' p IHp | Γ A₁ A₂ t₁ t₁' p IHp | Γ A₁ A₂ p IHp
                   | Γ₁ Γ₂ s | Γ₁ Γ₂ s | Γ₁ Γ₂ Γ₃ A s₁ s₂ t
                   | Γ₁ Γ₂ s
                   | Γ₁ Γ₂ A₁ A₂ s t₁ t₂
                   | Γ₁ Γ₂ A₁ A₂ s t | Γ₁ Γ₂ A₁ A₂ s t
                   | Γ₁ Γ₂ s | Γ₁ Γ₂ s n
                   | Γ A₁ A₂ t₁ t₂
                   | Γ A₁ A₂ t₁ t₂
                   | Γ t
                   | Γ A₁ A₂ t ].
    - (* ReflTermEq *)
      apply idpath.
    - (* SymTermEq *)
      exact (!IHp).
    - (* TransTermEq *)
      exact (IHp @ IHq).
    - (* SubstEq *)
      simpl.
      rewrite IHp, IHq.
      apply idpath.
    - (* PairEq *)
      simpl.
      rewrite IHp, IHq.
      apply idpath.
    - (* Pr1Eq *)
      simpl.
      rewrite IHp.
      apply idpath.
    - (* Pr2Eq *)
      simpl.
      rewrite IHp.
      apply idpath.
    - (* SuccEq *)
      simpl.
      rewrite IHp.
      apply idpath.
    - (* IdSubst *)
      simpl.
      hypersimplify.
      apply idpath.
    - (* SubstId *)
      simpl.
      hypersimplify.
      apply idpath.
    - (* CompSubst *)
      simpl.
      hypersimplify.
      apply idpath.
    - (* TTSubst *)
      simpl.
      hypersimplify.
      apply idpath.
    - (* PairSubst *)
      simpl.
      hypersimplify.
      apply idpath.
    - (* Pr1Subst *)
      simpl.
      hypersimplify.
      apply idpath.
    - (* Pr2Subst *)
      simpl.
      hypersimplify.
      apply idpath.
    - (* ZSubst *)
      simpl.
      rewrite subst_hd_nats_z.
      apply idpath.
    - (* SSubst *)
      simpl.
      rewrite subst_hd_nats_s.
      apply idpath.
    - (* PairPr1 *)
      simpl.
      hypersimplify.
      apply idpath.
    - (* PairPr2 *)
      simpl.
      hypersimplify.
      apply idpath.
    - (* TTEq *)
      simpl.
      apply hyperdoctrine_unit_eta.
    - (* PairEta *)
      simpl.
      apply hyperdoctrine_pair_eta.
  Qed.
                     
  Definition interpret_tm_weak_tripos
             {Γ A : Ty B}
             (t : Tm Γ A)
    : tm (interpret_ty_weak_tripos Γ) (interpret_ty_weak_tripos A).
  Proof.
    revert t.
    use (setquotuniv _ (make_hSet _ _)).
    - apply homset_property.
    - exact interpret_RawTm_weak_tripos.
    - abstract
        (intros t₁ t₂ ;
         use factor_through_squash ; [ apply homset_property | ] ;
         exact interpret_TmEq_weak_tripos).
  Defined.

  (** * 3. Interpretation of formulas *)
  Definition interpret_form_weak_tripos
             {Γ : Ty B}
             (φ : Form Γ)
    : form (interpret_ty_weak_tripos Γ).
  Proof.
    induction φ as [ Γ | Γ
                   | Γ φ IHφ ψ IHψ | Γ φ IHφ ψ IHψ  | Γ φ IHφ ψ IHψ
                   | Γ A φ IHφ | Γ A φ IHφ
                   | Γ A t₁ t₂
                   | Γ A t₁ t₂ ].
    - (* ⊤ *)
      exact ⊤.
    - (* ⊥ *)
      exact ⊥.
    - (* ∧ *)
      exact (IHφ ∧ IHψ).
    - (* ∨ *)
      exact (IHφ ∨ IHψ).
    - (* ⇒ *)
      exact (IHφ ⇒ IHψ).
    - (* ∀h *)
      exact (∀h IHφ).
    - (* ∃h *)
      exact (∃h IHφ).
    - (* ≡ *)
      exact (interpret_tm_weak_tripos t₁ ≡ interpret_tm_weak_tripos t₂).
    - (* ∈ *)
      exact (interpret_tm_weak_tripos t₁ ∈ interpret_tm_weak_tripos t₂)%weak_tripos.
  Defined.

  (** * 4. Substitution lemma for formulas *)
  Proposition interpret_subst_form_weak_tripos
              {Γ₁ Γ₂ : Ty B}
              (s : Tm Γ₁ Γ₂)
              (φ : Form Γ₂)
    : interpret_form_weak_tripos (subst_Form s φ)
      =
      (interpret_form_weak_tripos φ) [ interpret_tm_weak_tripos s ].
  Proof.
    revert Γ₁ s.
    induction φ as [ Γ₂ | Γ₂
                   | Γ₂ φ IHφ ψ IHψ | Γ₂ φ IHφ ψ IHψ  | Γ₂ φ IHφ ψ IHψ
                   | Γ₂ A φ IHφ | Γ₂ A φ IHφ
                   | Γ₂ A t₁ t₂
                   | Γ₂ A t₁ t₂ ] ;
      intros Γ₁ s.
    - (* ⊤ *)
      cbn.
      hypersimplify.
      apply idpath.
    - (* ⊥ *)
      cbn.
      hypersimplify.
      apply idpath.
    - (* ∧ *)
      simpl.
      hypersimplify.
      rewrite IHφ, IHψ.
      apply idpath.
    - (* ∨ *)
      simpl.
      hypersimplify.
      rewrite IHφ, IHψ.
      apply idpath.
    - (* ⇒ *)
      simpl.
      hypersimplify.
      rewrite IHφ, IHψ.
      apply idpath.
    - (* ∀h *)
      simpl.
      specialize (IHφ (Γ₁ ×h A) ⟨ s [ π₁ (var _) ]tm , π₂ (var _) ⟩)%hol.
      rewrite IHφ.
      clear IHφ.
      revert s.
      use setquotunivprop'.
      {
        intro.
        apply isaset_hyperdoctrine_formula.
      }
      intro s.
      refine (!_).
      apply forall_subst.
    - (* ∃h *)
      simpl.
      specialize (IHφ (Γ₁ ×h A) ⟨ s [ π₁ (var _) ]tm , π₂ (var _) ⟩)%hol.
      rewrite IHφ.
      clear IHφ.
      revert s.
      use setquotunivprop'.
      {
        intro.
        apply isaset_hyperdoctrine_formula.
      }
      intro s.
      refine (!_).
      apply exists_subst.
    - (* ≡ *)
      revert s.
      use setquotunivprop'.
      {
        intro.
        apply isaset_hyperdoctrine_formula.
      }
      intro s.
      revert t₁.
      use setquotunivprop'.
      {
        intro.
        apply isaset_hyperdoctrine_formula.
      }
      intro t₁.
      revert t₂.
      use setquotunivprop'.
      {
        intro.
        apply isaset_hyperdoctrine_formula.
      }
      intro t₂.
      simpl.
      hypersimplify.
      apply idpath.
    - (* ∈ *)
      revert s.
      use setquotunivprop'.
      {
        intro.
        apply isaset_hyperdoctrine_formula.
      }
      intro s.
      revert t₁.
      use setquotunivprop'.
      {
        intro.
        apply isaset_hyperdoctrine_formula.
      }
      intro t₁.
      revert t₂.
      use setquotunivprop'.
      {
        intro.
        apply isaset_hyperdoctrine_formula.
      }
      intro t₂.
      simpl.
      hypersimplify.
      apply idpath.
  Qed.    

  (** * 5. Interpretation of the provability relation *)
  Proposition interpret_prf_weak_tripos
              {Γ : Ty B}
              {Δ φ : Form Γ}
              (p : Prf Δ φ)
    : interpret_form_weak_tripos Δ ⊢ interpret_form_weak_tripos φ.
  Proof.
    induction p as [ Γ φ | Γ φ ψ χ p IHp q IHq | Γ₁ Γ₂ s φ ψ p IHp
                   | Γ Δ | Γ Δ φ p IHp
                   | Γ Δ φ₁ φ₂ p IHp q IHq | Γ Δ φ₁ φ₂ p IHp | Γ Δ φ₁ φ₂ p IHp
                   | Γ Δ φ₁ φ₂ p IHp | Γ Δ φ₁ φ₂ p IHp | Γ Δ φ₁ φ₂ ψ p IHp q IHq r IHr
                   | Γ Δ φ ψ p IHp | Γ Δ φ ψ p IHp q IHq
                   | Γ X Δ φ p IHp | Γ A Δ φ t p IHp
                   | Γ X Δ φ t p IHp | Γ A Δ ψ φ p IHp q IHq
                   | Γ X Δ t | Γ A Δ φ t₁ t₂ p IHp q IHq
                   | Γ Δ n | Γ Δ n m
                   | A Γ R ].
    - apply hyperdoctrine_hyp.
    - exact (hyperdoctrine_cut IHp IHq).
    - rewrite !interpret_subst_form_weak_tripos.
      apply hyperdoctrine_proof_subst.
      exact IHp.
    - simpl.
      apply truth_intro.
    - simpl in IHp.
      exact (false_elim _ _ IHp).
    - simpl.
      use conj_intro.
      + exact IHp.
      + exact IHq.
    - simpl in IHp.
      exact (conj_elim_left IHp).
    - simpl in IHp.
      exact (conj_elim_right IHp).
    - simpl.
      exact (disj_intro_left IHp).
    - simpl.
      exact (disj_intro_right IHp).
    - simpl in IHp, IHq, IHr.
      exact (disj_elim IHp IHq IHr).
    - simpl in IHp ; simpl.
      exact (impl_intro IHp).
    - simpl in IHq ; simpl.
      exact (impl_elim IHp IHq).
    - simpl.
      use forall_intro.
      refine (hyperdoctrine_cut _ IHp).
      rewrite interpret_subst_form_weak_tripos.
      apply hyperdoctrine_hyp.
    - simpl in IHp.
      refine (hyperdoctrine_cut _ _).
      {
        refine (forall_elim IHp _).
        exact (interpret_tm_weak_tripos t).
      }
      rewrite interpret_subst_form_weak_tripos.
      revert t.
      use setquotunivprop'.
      {
        intro.
        use invproofirrelevance.
        intros q₁ q₂.
        apply hyperdoctrine_proof_eq.
      }
      intro t.
      simpl.
      apply hyperdoctrine_hyp.
    - simpl.
      use exists_intro.
      {
        exact (interpret_tm_weak_tripos t).
      }
      refine (hyperdoctrine_cut IHp _).
      clear p IHp.
      rewrite interpret_subst_form_weak_tripos.
      revert t.
      use setquotunivprop'.
      {
        intro.
        use invproofirrelevance.
        intros q₁ q₂.
        apply hyperdoctrine_proof_eq.
      }
      intros t.
      simpl.
      apply hyperdoctrine_hyp.
    - simpl in IHp, IHq.
      rewrite !interpret_subst_form_weak_tripos in IHq.
      exact (exists_elim IHp IHq).
    - simpl.
      apply hyperdoctrine_refl.
    - simpl in IHp.
      rewrite interpret_subst_form_weak_tripos in IHq.
      revert t₁ p IHp q IHq.
      use setquotunivprop'.
      {
        intro.
        do 4 (use impred ; intro).
        use invproofirrelevance.
        intros q₁ q₂.
        apply hyperdoctrine_proof_eq.
      }
      intros t₁.
      revert t₂.
      use setquotunivprop'.
      {
        intro.
        do 4 (use impred ; intro).
        use invproofirrelevance.
        intros q₁ q₂.
        apply hyperdoctrine_proof_eq.
      }
      intros t₂ p IHp q IHq.
      refine (hyperdoctrine_cut _ _).
      {
        simple refine (hyperdoctrine_eq_elim _ IHp _).
        {
          exact (interpret_form_weak_tripos φ).
        }
        exact IHq.
      }
      rewrite interpret_subst_form_weak_tripos.
      apply hyperdoctrine_hyp.
    - revert n.
      use setquotunivprop'.
      {
        intro.
        use invproofirrelevance.
        intros p q.
        apply hyperdoctrine_proof_eq.
      }
      intro n.
      apply (first_order_hyperdoctrine_nats_z_neq_s N).
    - revert p IHp.
      revert n.
      use setquotunivprop'.
      {
        intro.
        do 2 (use impred ; intro).
        use invproofirrelevance.
        intros q₁ q₂.
        apply hyperdoctrine_proof_eq.
      }
      intro n.
      revert m.
      use setquotunivprop'.
      {
        intro.
        do 2 (use impred ; intro).
        use invproofirrelevance.
        intros q₁ q₂.
        apply hyperdoctrine_proof_eq.
      }
      intro m.
      intros p IHp.
      simpl in IHp ; simpl.
      apply first_order_hyperdoctrine_nats_s_mono.
      exact IHp.
    - simpl.
      refine (hyperdoctrine_cut _ _).
      {
        exact (pr22 (pr21 H (interpret_ty_weak_tripos A))
                 (interpret_ty_weak_tripos Γ)
                 (interpret_form_weak_tripos R)).
      }
      simpl.
      rewrite interpret_subst_form_weak_tripos.
      apply hyperdoctrine_hyp.
  Qed.

  Definition weak_tripos_nats_validity
             {Γ : Ty B}
             (φ : Form Γ)
    : UU
    := ⊤ ⊢ interpret_form_weak_tripos φ.
End Interpretation.

Notation "H ⊨_{ J } φ" := (weak_tripos_nats_validity H J φ) (at level 100) : hyperdoctrine.
