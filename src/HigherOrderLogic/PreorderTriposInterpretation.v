(**

 Interpretation of a fragment of higher-order logic in pretoposes

 We show how to interpret a fragment of higher-order logic in pretoposes. Specifically,
 we look at the interpretation of types, terms, and formulas. There are some complications
 with interpret full higher-order logic in a preorder tripos. In higher-order logic, we
 assume that all connectives are preserved by substitution up to equality. However, in
 a preorder tripos, the preservation requirements are not that strong: we only have that
 the formulas are interderivable (unless we add strong assumptions). This difference is
 not a problem if we are only interested in interpreting types, terms, and formulas. In
 addition, the interpretation of this fragment is sufficient in case we want to reason
 about the logic of the completion of a preorder tripos. The completion is a weak tripos,
 and thus we can interpret the whole of higher-order logic in it, and to reduce the logic
 of the completion to the preorder tripos, we only need the interpretation of types, terms
 and formulas.

 Content
 1. Interpretation of types
 2. Interpretation of terms
 3. Interpretation of formulas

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

Section PreorderTriposInterpretation.
  Context {B : UU}
          (H : preorder_tripos_with_nats)
          (J : B → ty H).
  
  Let N : first_order_preorder_hyperdoctrine_nats H
    := nats_of_preorder_tripos_with_nats H.

  (** * 1. Interpretation of types *)
  Definition interpret_ty_preorder_tripos
             (A : Ty B)
    : ty H.
  Proof.
    induction A as [ b | | | A IHA | A₁ IHA₁ A₂ IHA₂ ].
    - exact (J b).
    - exact 𝟙.
    - exact N.
    - exact (preorder_tripos_power IHA).
    - exact (IHA₁ ×h IHA₂).
  Defined.

  (** * 2. Interpretation of terms *)
  Definition interpret_RawTm_preorder_tripos
             {Γ A : Ty B}
             (t : RawTm Γ A)
    : tm (interpret_ty_preorder_tripos Γ) (interpret_ty_preorder_tripos A).
  Proof.
    induction t as [ Γ | A₁ A₂ A₃ t₁ IHt₁ t₂ IHt₂
                   | Γ
                   | Γ A₁ A₂ t₁ IHt₁ t₂ IHt₂ | Γ A₁ A₂ t IHt | Γ A₁ A₂ t IHt
                   | Γ | Γ t IHt ] ;
      simpl.
    - exact (tm_var _).
    - exact (IHt₂ [ IHt₁ ]tm).
    - exact !!.
    - exact ⟨ IHt₁ , IHt₂ ⟩.
    - exact (π₁ IHt).
    - exact (π₂ IHt).
    - exact (hd_nats_z_pre N _).
    - exact (hd_nats_s_pre N IHt).
  Defined.

  Proposition interpret_TmEq_preorder_tripos
              {Γ A : Ty B}
              {t₁ t₂ : RawTm Γ A}
              (p : TermEq t₁ t₂)
    : interpret_RawTm_preorder_tripos t₁ = interpret_RawTm_preorder_tripos t₂.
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
    - apply idpath.
    - exact (!IHp).
    - exact (IHp @ IHq).
    - simpl.
      rewrite IHp, IHq.
      apply idpath.
    - simpl.
      rewrite IHp, IHq.
      apply idpath.
    - simpl.
      rewrite IHp.
      apply idpath.
    - simpl.
      rewrite IHp.
      apply idpath.
    - simpl.
      rewrite IHp.
      apply idpath.
    - simpl.
      hypersimplify.
      apply idpath.
    - simpl.
      hypersimplify.
      apply idpath.
    - simpl.
      hypersimplify.
      apply idpath.
    - simpl.
      hypersimplify.
      apply idpath.
    - simpl.
      hypersimplify.
      apply idpath.
    - simpl.
      hypersimplify.
      apply idpath.
    - simpl.
      hypersimplify.
      apply idpath.
    - simpl.
      unfold hd_nats_z_pre.
      hypersimplify.
      apply idpath.
    - simpl.
      unfold hd_nats_s_pre.
      hypersimplify.
      apply idpath.
    - simpl.
      hypersimplify.
      apply idpath.
    - simpl.
      hypersimplify.
      apply idpath.
    - simpl.
      apply hyperdoctrine_unit_eta.
    - simpl.
      apply hyperdoctrine_pair_eta.
  Qed.
                     
  Definition interpret_tm_preorder_tripos
             {Γ A : Ty B}
             (t : Tm Γ A)
    : tm (interpret_ty_preorder_tripos Γ) (interpret_ty_preorder_tripos A).
  Proof.
    revert t.
    use (setquotuniv _ (make_hSet _ _)).
    - apply homset_property.
    - exact interpret_RawTm_preorder_tripos.
    - abstract
        (intros t₁ t₂ ;
         use factor_through_squash ; [ apply homset_property | ] ;
         exact interpret_TmEq_preorder_tripos).
  Defined.

  (** * 3. Interpretation of formulas *)
  Definition interpret_form_preorder_tripos
             {Γ : Ty B}
             (φ : Form Γ)
    : form (interpret_ty_preorder_tripos Γ).
  Proof.
    induction φ as [ Γ | Γ
                   | Γ φ IHφ ψ IHψ | Γ φ IHφ ψ IHψ  | Γ φ IHφ ψ IHψ
                   | Γ A φ IHφ | Γ A φ IHφ
                   | Γ A t₁ t₂
                   | Γ A t₁ t₂ ].
    - exact first_order_preorder_hyperdoctrine_truth.
    - exact first_order_preorder_hyperdoctrine_false.
    - exact (first_order_preorder_hyperdoctrine_conj IHφ IHψ).
    - exact (first_order_preorder_hyperdoctrine_disj IHφ IHψ).
    - exact (first_order_preorder_hyperdoctrine_impl IHφ IHψ).
    - exact (first_order_preorder_hyperdoctrine_forall IHφ).
    - exact (first_order_preorder_hyperdoctrine_exists IHφ).
    - exact (first_order_preorder_hyperdoctrine_equal
               (interpret_tm_preorder_tripos t₁)
               (interpret_tm_preorder_tripos t₂)).
    - exact ((preorder_tripos_in _) [ ⟨ interpret_tm_preorder_tripos t₁
                                        ,
                                        interpret_tm_preorder_tripos t₂ ⟩ ]).
  Defined.

  Definition preorder_tripos_nats_validity
             {Γ : Ty B}
             (φ : Form Γ)
    : UU
    := first_order_preorder_hyperdoctrine_truth ⊢ interpret_form_preorder_tripos φ.
End PreorderTriposInterpretation.
