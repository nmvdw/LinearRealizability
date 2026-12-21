(**

 Interpretation of higher-order logic in the tripos-to-topos construction

 We give an interpretation of higher-order logic with functions into the tripos-to-topos
 construction. To do so, we interpret
 - Types as partial setoids
 - Terms as morphisms of partial setoids
 - Formulas as subobject of partial setoids
 The interpretation of types, terms, and formulas is direct, because we already sshowed
 that the tripos-to-topos construction supports a wide variety of structure.

 One trick that we use in the formalization, is that to give the interpretation of types,
 we use the interpretation of types in the corresponding tripos instead of constructing
 the desired partial setoid directly. Specifically, every type in higher-order logic (with
 functions) gives rise to a type in higher-order logic (without functions), and the former
 can be interpreted in the tripos. We construct a partial equivalence relation on the
 interpretation of the translated type, and that gives us the desired partial setoid.

 Content
 1. Interpretation of types
 2. Interpretation of terms
 3. Interpretation of formulas

 *)
Require Import UniMath.MoreFoundations.All.
Require Import UniMath.CategoryTheory.Core.Prelude.
Require Import UniMath.CategoryTheory.DisplayedCats.Core.
Require Import UniMath.CategoryTheory.Limits.Terminal.
Require Import UniMath.CategoryTheory.Hyperdoctrines.Hyperdoctrine.
Require Import UniMath.CategoryTheory.Hyperdoctrines.HyperdoctrineNat.
Require Import UniMath.CategoryTheory.Hyperdoctrines.FirstOrderHyperdoctrine.
Require Import UniMath.CategoryTheory.Hyperdoctrines.Tripos.
Require Import UniMath.CategoryTheory.Hyperdoctrines.TriposToTopos.
Require Import UniMath.CategoryTheory.Hyperdoctrines.PartialEqRels.InternalLogic.

Require Import HigherOrderLogic.HOL.
Require Import HigherOrderLogic.HOLFunctions.
Require Import HigherOrderLogic.WeakTriposInterpretation.
Require Import HigherOrderLogic.TriposToTopos.Translation.

Section TriposToToposHOL.
  Context (H : weak_tripos_with_nats).

  Let N : first_order_hyperdoctrine_nats H
    := nats_of_weak_tripos_with_nats H.

  Let B : UU := (ty H)%hd.
  Let I : B → (ty H)%hd := λ x, x.

  (** * 1. Interpretation of types *)
  Definition interpret_ty_tripos_to_topos_per
             (A : TyF B)
    : per (interpret_ty_weak_tripos H I (TyF_to_Ty B A)).
  Proof.
    induction A as [ b | | | A IHA | A₁ IHA₁ A₂ IHA₂ | A₁ IHA₁ A₂ IHA₂ ].
    - (* Base b *)
      exact (eq_per _).
    - (* 𝟙 *)
      exact (eq_per _).
    - (* ℕ *)
      exact (nat_per N).
    - (* ℙ A *)
      exact (power_set_per (make_partial_setoid _ IHA)).
    - (* A₁ ×h A₂ *)
      exact (prod_per
               (make_partial_setoid _ IHA₁)
               (make_partial_setoid _ IHA₂)).
    - (* A₁ ⟶ A₂ *)
      exact (exp_partial_setoid_per
               (make_partial_setoid _ IHA₁)
               (make_partial_setoid _ IHA₂)).
  Defined.

  Definition interpret_ty_tripos_to_topos
             (A : TyF B)
    : partial_setoid H
    := make_partial_setoid
         (interpret_ty_weak_tripos H I (TyF_to_Ty B A))
         (interpret_ty_tripos_to_topos_per A).

  (** * 2. Interpretation of terms *)
  Definition interpret_rawtm_tripos_to_topos
             {Γ A : TyF B}
             (t : RawTmF Γ A)
    : partial_setoid_morphism
        (interpret_ty_tripos_to_topos Γ)
        (interpret_ty_tripos_to_topos A).
  Proof.
    induction t as [ Γ | A₁ A₂ A₃ t₁ IHt₁ t₂ IHt₂
                   | Γ
                   | Γ A₁ A₂ t₁ IHt₁ t₂ IHt₂ | Γ A₁ A₂ t IHt | Γ A₁ A₂ t IHt
                   | Γ | Γ t IHt ].
    - (* IdF *)
      apply id_partial_setoid_morphism.
    - (* SubstF *)
      exact (partial_setoid_comp_morphism IHt₁ IHt₂).
    - (* TTF *)
      apply partial_setoid_morphism_to_terminal.
    - (* PairF *)
      exact (pair_partial_setoid_morphism IHt₁ IHt₂).
    - (* Pr1F *)
      exact (partial_setoid_comp_morphism
               IHt
               (partial_setoid_pr1
                  (interpret_ty_tripos_to_topos A₁)
                  (interpret_ty_tripos_to_topos A₂))).
    - (* Pr2F *)
      exact (partial_setoid_comp_morphism
               IHt
               (partial_setoid_pr2
                  (interpret_ty_tripos_to_topos A₁)
                  (interpret_ty_tripos_to_topos A₂))).
    - (* ZeroF *)
      exact (partial_setoid_comp_morphism
               (partial_setoid_morphism_to_terminal _)
               (nat_per_Z N)).
    - (* SuccF *)
      exact (partial_setoid_comp_morphism
               IHt
               (nat_per_S N)).
  Defined.

  Proposition interpret_tmeq_tripos_to_topos
              {Γ A : TyF B}
              {t₁ t₂ : RawTmF Γ A}
              (p : TermEqF t₁ t₂)
    : interpret_rawtm_tripos_to_topos t₁
      =
      interpret_rawtm_tripos_to_topos t₂.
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
    - (* ReflTermEqF *)
      apply idpath.
    - (* SymTermEqF *)
      exact (!IHp).
    - (* TransTermEqF *)
      exact (IHp @ IHq).
    - (* SubstEqF *)
      simpl.
      rewrite IHp, IHq.
      apply idpath.
    - (* PairEqF *)
      simpl.
      rewrite IHp, IHq.
      apply idpath.
    - (* Pr1EqF *)
      simpl.
      rewrite IHp.
      apply idpath.
    - (* Pr2EqF *)
      simpl.
      rewrite IHp.
      apply idpath.
    - (* SuccEqF *)
      simpl.
      rewrite IHp.
      apply idpath.
    - (* IdSubstF *)
      simpl.
      apply (id_right (C := category_of_partial_setoids H)).
    - (* SubstIdF *)
      simpl.
      apply (id_left (C := category_of_partial_setoids H)).
    - (* CompSubstF *)
      simpl.
      apply (assoc' (C := category_of_partial_setoids H)).
    - (* TTSubstF *)
      simpl.
      apply (TerminalArrowEq (T := terminal_partial_setoid H)).
    - (* PairSubstF *)
      simpl.
      use (pair_partial_setoid_morphism_unique
             (partial_setoid_comp_morphism
                (interpret_rawtm_tripos_to_topos s)
                (interpret_rawtm_tripos_to_topos t₁))
             (partial_setoid_comp_morphism
                (interpret_rawtm_tripos_to_topos s)
                (interpret_rawtm_tripos_to_topos t₂))).
      + etrans.
        {
          apply (assoc' (C := category_of_partial_setoids H)).
        }
        apply maponpaths.
        apply pair_partial_setoid_morphism_pr1.
      + etrans.
        {
          apply (assoc' (C := category_of_partial_setoids H)).
        }
        apply maponpaths.
        apply pair_partial_setoid_morphism_pr2.
    - (* Pr1SubstF *)
      simpl.
      apply (assoc (C := category_of_partial_setoids H)).
    - (* Pr2SubstF *)
      simpl.
      apply (assoc (C := category_of_partial_setoids H)).
    - (* ZSubstF *)
      simpl.
      etrans.
      {
        apply (assoc (C := category_of_partial_setoids H)).
      }
      apply maponpaths_2.
      apply (TerminalArrowEq (T := terminal_partial_setoid H)).
    - (* SSubstF *)
      simpl.
      apply (assoc (C := category_of_partial_setoids H)).
    - (* PairPr1F *)
      simpl.
      exact (pair_partial_setoid_morphism_pr1
               (interpret_rawtm_tripos_to_topos t₁)
               (interpret_rawtm_tripos_to_topos t₂)).
    - (* PairPr2F *)
      simpl.
      exact (pair_partial_setoid_morphism_pr2
               (interpret_rawtm_tripos_to_topos t₁)
               (interpret_rawtm_tripos_to_topos t₂)).
    - (* TTEqF *)
      apply (TerminalArrowEq (T := terminal_partial_setoid H)).
    - (* PairEtaF *)
      simpl.
      use (pair_partial_setoid_morphism_unique
             (partial_setoid_comp_morphism
                (interpret_rawtm_tripos_to_topos t)
                (partial_setoid_pr1
                   (interpret_ty_tripos_to_topos A₁)
                   (interpret_ty_tripos_to_topos A₂)))
             (partial_setoid_comp_morphism
                (interpret_rawtm_tripos_to_topos t)
                (partial_setoid_pr2
                   (interpret_ty_tripos_to_topos A₁)
                   (interpret_ty_tripos_to_topos A₂)))).
      + apply idpath.
      + apply idpath.
  Qed.
          
  Definition interpret_tm_tripos_to_topos
             {Γ A : TyF B}
             (t : TmF Γ A)
    : partial_setoid_morphism
        (interpret_ty_tripos_to_topos Γ)
        (interpret_ty_tripos_to_topos A).
  Proof.
    revert t.
    use (setquotuniv _ (make_hSet _ _)).
    - apply isaset_partial_setoid_morphism.
    - exact (λ t, interpret_rawtm_tripos_to_topos t).
    - abstract
        (intros t₁ t₂ ;
         use factor_through_squash ; [ apply setproperty | ]  ;
         intro p ;
         exact (interpret_tmeq_tripos_to_topos p)).
  Defined.

  (** * 3. Interpretation of formulas *)  
  Definition interpret_form_tripos_to_topos
             {Γ : TyF B}
             (φ : FormF Γ)
    : per_subobject (interpret_ty_tripos_to_topos Γ).
  Proof.
    induction φ as [ Γ | Γ
                   | Γ φ IHφ ψ IHψ | Γ φ IHφ ψ IHψ  | Γ φ IHφ ψ IHψ
                   | Γ A φ IHφ | Γ A φ IHφ
                   | Γ A t₁ t₂
                   | Γ A t₁ t₂
                   | Γ A₁ A₂ f x y ].
    - (* ⊤ *)
      exact (per_subobject_truth _ _).
    - (* ⊥ *)
      exact (per_subobject_false _ _).
    - (* ∧ *)
      exact (per_subobject_conj _ IHφ IHψ).
    - (* ∨ *)
      exact (per_subobject_disj _ IHφ IHψ).
    - (* ⇒ *)
      exact (per_subobject_impl _ IHφ IHψ).
    - (* ∀h *)
      simple refine (per_subobject_forall _).
      + exact (interpret_ty_tripos_to_topos A).
      + exact IHφ.
    - (* ∃h *)
      simple refine (per_subobject_exists _).
      + exact (interpret_ty_tripos_to_topos A).
      + exact IHφ.
    - (* ≡ *)
      exact (per_subobject_subst
               (pair_partial_setoid_morphism
                  (interpret_tm_tripos_to_topos t₁)
                  (interpret_tm_tripos_to_topos t₂))
               (per_subobject_equality (per_subobject_truth _ _))).
    - (* ∈ *)
      exact (per_subobject_subst
               (pair_partial_setoid_morphism
                  (interpret_tm_tripos_to_topos t₁)
                  (interpret_tm_tripos_to_topos t₂))
               (power_set_partial_setoid_in _)).
    - (* FunEq *)
      exact (per_subobject_subst
               (pair_partial_setoid_morphism
                  (interpret_tm_tripos_to_topos f)
                  (pair_partial_setoid_morphism
                     (interpret_tm_tripos_to_topos x)
                     (interpret_tm_tripos_to_topos y)))
               (function_maps_per_subobject
                  _
                  (interpret_ty_tripos_to_topos A₁)
                  (interpret_ty_tripos_to_topos A₂))).
  Defined.

  Definition validity_tripos_to_topos
             {Γ : TyF B}
             (φ : FormF Γ)
    : UU
    := per_subobject_mor_law
        (id_partial_setoid_morphism _)
        (per_subobject_truth _ _)
        (interpret_form_tripos_to_topos φ).

  Proposition isaprop_validity_tripos_to_topos
              {Γ : TyF B}
              (φ : FormF Γ)
    : isaprop (validity_tripos_to_topos φ).
  Proof.
    exact (isaprop_per_subobject_mor_law _ _ _).
  Qed.
End TriposToToposHOL.

Notation "H ⊨ φ" := (@validity_tripos_to_topos H _ φ) (at level 100) : hyperdoctrine.
