(**

 The realizability interpretation of higher-order logic

 Every PCA induces a realizability tripos and thus also a realizability topos. In
 this file, we give the forcing relation for the realizability tripos. We also give
 convenient descriptions for the definedness predicate and the equality relation
 that are used to translate the internal logic of the topos back to the tripos. The
 forcing relation corresponds to what one would expect (same as Kleene realiability),
 and the equality relation and definedness predicate are simplified using the forcing
 relation. Finally, we translate some standard axioms to the realizability tripos.

 Content
 1. Validity in the realizability topos
 2. The forcing relation
 3. Description of the forcing relation
 4. The equality relation
 5. Types whose equality relation is equality in the tripos
 6. The definedness relation
 6.1. Definedness for base types
 6.2. Definedness for the unit type
 6.3. Definedness for the natural numbers
 6.4. Definedness for binary products
 6.5. Definedness for power sets
 6.6. Definedness for function types
 7. Special instances for function types
 8. Translation of some axioms to the realizability tripos

 *)
Require Import UniMath.MoreFoundations.All.
Require Import UniMath.CategoryTheory.Core.Prelude.
Require Import UniMath.CategoryTheory.Hyperdoctrines.Hyperdoctrine.
Require Import UniMath.CategoryTheory.Hyperdoctrines.HyperdoctrineNat.
Require Import UniMath.CategoryTheory.Hyperdoctrines.FirstOrderHyperdoctrine.
Require Import UniMath.CategoryTheory.Hyperdoctrines.PreorderHyperdoctrineSubst.
Require Import UniMath.CategoryTheory.Hyperdoctrines.Tripos.

Require Import Basics.CombinatoryAlgebra.
Require Import Basics.BIAlgebra.
Require Import Basics.Completeness.
Require Import Basics.Combinators.
Require Import RealizabilityTopos.RealizabilityTripos.
Require Import RealizabilityTopos.Construction.
Require Import HigherOrderLogic.HOL.
Require Import HigherOrderLogic.HOLFunctions.
Require Import HigherOrderLogic.WeakTriposInterpretation.
Require Import HigherOrderLogic.PreorderTriposInterpretation.
Require Import HigherOrderLogic.CompletionInterpretation.
Require Import HigherOrderLogic.TriposToTopos.Translation.
Require Import HigherOrderLogic.TriposToTopos.Interpretation.
Require Import HigherOrderLogic.TriposToTopos.Correctness.
Require Import HigherOrderLogic.Statements.

Local Open Scope ca.
Local Open Scope hd.

Section RealizabilityHOL.
  Context (A : combinatory_algebra).

  Let H : preorder_tripos_with_nats := realizability_preorder_tripos_with_nats A.
  Let Hc : weak_tripos_with_nats := realizability_weak_tripos_with_nats A.
  Let Hs : first_order_preorder_hyperdoctrine_subst_law H
    := realizability_first_order_preoder_hyperdoctrine_subst_laws A.

  Local Notation "[ X ]" := (interpret_ty_preorder_tripos H (λ z, z) X : hSet).
  Local Notation "⦃ t ⦄" := (interpret_tm_preorder_tripos H (λ z, z) t).
  Local Notation "⟦ φ ⟧" := (interpret_form_preorder_tripos H (λ z, z) φ).
  
  Local Notation "t₁ ~_{ X } t₂"
    := ((tripos_to_topos_eq (ty H) X%holF) [ ⟨ t₁ , t₂ ⟩ ])%hol (at level 70).
  Local Notation "D_{ X } t"
    := ((tripos_to_topos_def (ty H) X%holF) [ t ])%hol (at level 70).

  Local Open Scope hd.
  Local Open Scope hol.

  (** * 1. Validity in the realizability topos *)
  Proposition realizability_topos_validity
              {Γ : TyF hSet}
              (φ : FormF Γ)
              (p : preorder_tripos_nats_validity
                     H
                     (λ z, z)
                     (tripos_to_topos_def (ty H) Γ
                      ⇒ tripos_to_topos_Form (ty H) φ))
    : Hc ⊨ φ.
  Proof.
    use (@tripos_to_topos_soundness Hc Γ φ).
    use (@validity_completion
           hSet
           H
           (λ z, z)).
    exact p.
  Qed.     

  (** * 2. The forcing relation *)
  Definition realizability_forces
             {Γ : Ty hSet}
             (φ : Form Γ)
             (a : A)
             (γ : [ Γ ])
    : hProp
    := (⟦ φ ⟧) γ a.

  Notation "a ⊩_{ γ } φ" := (realizability_forces φ a γ) (at level 100).

  Proposition rz_forces_pretopos_validity
              {Γ : Ty hSet}
              (φ : Form Γ)
              (p : ∃ (a : A), ∏ (γ : [ Γ ]), a ⊩_{ γ } φ)
    : preorder_tripos_nats_validity H (λ z, z) φ.
  Proof.
    revert p.
    use factor_through_squash_hProp.
    intros (a & p).
    use hinhpr.
    refine (K · a ,, _).
    cbn.
    intros γ b [ ].
    rewrite combinatory_algebra_k_eq.
    exact (p γ).
  Qed.

  (** * 3. Description of the forcing relation *)
  Proposition rz_forces_top
              {Γ : Ty hSet}
              (a : A)
              (γ : [ Γ ])
    : (a ⊩_{ γ } ⊤) = htrue.
  Proof.
    cbn.
    apply idpath.
  Qed.

  Proposition rz_forces_bot
              {Γ : Ty hSet}
              (a : A)
              (γ : [ Γ ])
    : (a ⊩_{ γ } ⊥) = hfalse.
  Proof.
    cbn.
    apply idpath.
  Qed.

  Proposition rz_forces_conj
              {Γ : Ty hSet}
              (φ ψ : Form Γ)
              (a : A)
              (γ : [ Γ ])
    : (a ⊩_{ γ } φ ∧ ψ) = hconj ((π₁ · a)%ca ⊩_{ γ } φ) ((π₂ · a)%ca ⊩_{ γ } ψ).
  Proof.
    simpl.
    apply idpath.
  Qed.

  Proposition rz_forces_disj
              {Γ : Ty hSet}
              (φ ψ : Form Γ)
              (a : A)
              (γ : [ Γ ])
    : (a ⊩_{ γ } φ ∨ ψ)
      =
      hdisj
        (hconj
           (K = (π₁ · a)%ca)%logic
           ((π₂ · a)%ca ⊩_{ γ } φ))
        (hconj
           (K* = (π₁ · a)%ca)%logic
           ((π₂ · a)%ca ⊩_{ γ } ψ)).
  Proof.
    simpl.
    apply idpath.
  Qed.

  Proposition rz_forces_impl
              {Γ : Ty hSet}
              (φ ψ : Form Γ)
              (a : A)
              (γ : [ Γ ])
    : (a ⊩_{ γ } φ ⇒ ψ)
      =
      (∀ (b : A), (b ⊩_{ γ } φ) ⇒ (a · b ⊩_{ γ } ψ))%logic.
  Proof.
    simpl.
    apply idpath.
  Qed.

  Proposition rz_forces_neg
              {Γ : Ty hSet}
              (φ : Form Γ)
              (a : A)
              (γ : [ Γ ])
    : (a ⊩_{ γ } ¬φ)
      =
      (∀ (b : A), (b ⊩_{ γ } φ) ⇒ hfalse)%logic.
  Proof.
    simpl.
    apply idpath.
  Qed.

  Proposition rz_forces_forall
              {Γ X : Ty hSet}
              (φ : Form (Γ ×h X))
              (a : A)
              (γ : [ Γ ])
    : (a ⊩_{ γ } ∀h φ) = ∀ (x : [ X ]), a ⊩_{ γ ,, x } φ.
  Proof.
    simpl.
    apply idpath.
  Qed.

  Proposition rz_forces_exists
              {Γ X : Ty hSet}
              (φ : Form (Γ ×h X))
              (a : A)
              (γ : [ Γ ])
    : (a ⊩_{ γ } ∃h φ) = ∃ (x : [ X ]), a ⊩_{ γ ,, x } φ.
  Proof.
    simpl.
    apply idpath.
  Qed.

  Proposition rz_forces_eq
              {Γ X : Ty hSet}
              (t₁ t₂ : Tm Γ X)
              (a : A)
              (γ : [ Γ ])
    : (a ⊩_{ γ } t₁ ≡ t₂) = (⦃ t₁ ⦄ γ = ⦃ t₂ ⦄ γ)%logic.
  Proof.
    use weqtopathshProp.
    cbn.
    use invweq.
    apply weqtodirprodwithunit.
  Qed.

  Proposition rz_forces_in
              {Γ X : Ty hSet}
              (t : Tm Γ X)
              (α : Tm Γ (ℙ X)%hol)
              (a : A)
              (γ : [ Γ ])
    : (a ⊩_{ γ } t ∈ α) = ⦃ α ⦄ γ (⦃ t ⦄ γ) a.
  Proof.
    cbn.
    apply idpath.
  Qed.

  Proposition rz_forces_subst
              {Γ Δ : Ty hSet}
              (s : Tm Γ Δ)
              (φ : Form Δ)
              (a : A)
              (γ : [ Γ ])
    : (a ⊩_{ γ } (φ [ s ])) = (a ⊩_{ ⦃ s ⦄ γ } φ).
  Proof.
    unfold realizability_forces.
    rewrite (interpret_subst_form_preorder_tripos
               H
               (λ z, z)
               (realizability_first_order_preoder_hyperdoctrine_subst_laws A)).
    apply idpath.
  Qed.

  #[local] Opaque realizability_forces.

  (** * 4. The equality relation *)
  Proposition rz_base_eq
              {X : hSet}
              (a : A)
              {Γ : Ty hSet}
              (t₁ t₂ : Tm Γ (Base X))
              (γ : [ Γ ])
    : (a ⊩_{ γ } (t₁ ~_{ BaseF X } t₂))
      =
      (⦃ t₁ ⦄ γ = ⦃ t₂ ⦄ γ)%logic.
  Proof.
    use weqtopathshProp.
    simpl.
    rewrite Pr1Tm_Subst.
    rewrite Pr2Tm_Subst.
    rewrite !Id_SubstTm.
    rewrite PairPr1Tm.
    rewrite PairPr2Tm.
    use invweq.
    apply weqtodirprodwithunit.
  Qed.

  Proposition rz_unit_eq
              (a : A)
              {Γ : Ty hSet}
              (t₁ t₂ : Tm Γ (𝟙%hol))
              (γ : [ Γ ])
    : (a ⊩_{ γ } (t₁ ~_{ 𝟙 } t₂))
      =
      htrue.
  Proof.
    simpl.
    apply idpath.
  Qed.

  Proposition rz_nat_eq
              (a : A)
              {Γ : Ty hSet}
              (t₁ t₂ : Tm Γ (ℕ%hol))
              (γ : [ Γ ])
    : (a ⊩_{ γ } (t₁ ~_{ ℕ } t₂))
      =
      (⦃ t₁ ⦄ γ = ⦃ t₂ ⦄ γ)%logic.
  Proof.
    use weqtopathshProp.
    simpl.
    rewrite Pr1Tm_Subst.
    rewrite Pr2Tm_Subst.
    rewrite !Id_SubstTm.
    rewrite PairPr1Tm.
    rewrite PairPr2Tm.
    use invweq.
    apply weqtodirprodwithunit.
  Qed.

  Proposition rz_prod_eq
              {Γ : Ty hSet}
              {X₁ X₂ : TyF hSet}
              (a : A)
              (t₁ t₂ : Tm Γ (TyF_to_Ty hSet (X₁ ×h X₂)%holF))
              (γ : [ Γ ])
    : (a ⊩_{ γ } (t₁ ~_{ X₁ ×h X₂ } t₂))
      =
      hconj
        (π₁%ca · a ⊩_{ γ } (π₁ t₁ ~_{ X₁ } π₁ t₂))
        (π₂%ca · a ⊩_{ γ } (π₂ t₁ ~_{ X₂ } π₂ t₂)).
  Proof.
    simpl.
    rewrite rz_forces_conj.
    rewrite !rz_forces_subst.
    rewrite !interpret_pair_tm_preorder_tripos.
    rewrite !interpret_pr1_tm_preorder_tripos.
    rewrite !interpret_pr2_tm_preorder_tripos.
    apply idpath.
  Qed.

  Proposition rz_pow_eq
              {Γ : Ty hSet}
              {X : TyF hSet}
              (a : A)
              (α β : Tm Γ (TyF_to_Ty hSet (ℙ X)%holF))
              (γ : [ Γ ])
    : (a ⊩_{ γ } (α ~_{ ℙ X } β))
      =
      (∀ (x : [ TyF_to_Ty hSet X ]),
       hconj
         (∀ (b : A), ⦃ β ⦄ γ x b ⇒ ⦃ α ⦄ γ x (π₁ · a · b)%ca)
         (∀ (b : A), ⦃ α ⦄ γ x b ⇒ ⦃ β ⦄ γ x (π₂ · a · b)%ca))%logic.
  Proof.
    simpl.
    rewrite rz_forces_forall.
    apply maponpaths.
    use funextsec.
    intro x.
    rewrite rz_forces_conj.
    rewrite !rz_forces_impl.
    etrans.
    {
      apply maponpaths_2.
      apply maponpaths.
      use funextsec.
      intro b.
      rewrite !rz_forces_in.
      rewrite !interpret_subst_tm_preorder_tripos.
      rewrite !interpret_pr2_tm_preorder_tripos.
      rewrite !interpret_pr1_tm_preorder_tripos.
      rewrite !interpret_id_tm_preorder_tripos.
      rewrite !interpret_pair_tm_preorder_tripos.
      rewrite !interpret_pr2_tm_preorder_tripos.
      rewrite !interpret_id_tm_preorder_tripos.
      rewrite !PairTm_Subst.
      rewrite !interpret_pair_tm_preorder_tripos.
      rewrite !interpret_subst_tm_preorder_tripos.
      cbn.
      apply idpath.
    }
    etrans.
    {
      do 2 apply maponpaths.
      use funextsec.
      intro b.
      rewrite !rz_forces_in.
      rewrite !interpret_subst_tm_preorder_tripos.
      rewrite !interpret_pr2_tm_preorder_tripos.
      rewrite !interpret_pr1_tm_preorder_tripos.
      rewrite !interpret_id_tm_preorder_tripos.
      rewrite !interpret_pair_tm_preorder_tripos.
      rewrite !interpret_pr2_tm_preorder_tripos.
      rewrite !interpret_id_tm_preorder_tripos.
      rewrite !PairTm_Subst.
      rewrite !interpret_pair_tm_preorder_tripos.
      rewrite !interpret_subst_tm_preorder_tripos.
      cbn.
      apply idpath.
    }
    apply idpath.
  Qed.

  Proposition rz_fun_eq
              {Γ : Ty hSet}
              {X₁ X₂ : TyF hSet}
              (a : A)
              (f g : Tm Γ (TyF_to_Ty hSet (X₁ ⟶ X₂)%holF))
              (γ : [ Γ ])
    : (a ⊩_{ γ } (f ~_{ X₁ ⟶ X₂ } g))
      =
      (∀ (x : [ TyF_to_Ty hSet X₁ ])
         (y : [ TyF_to_Ty hSet X₂ ]),
       hconj
         (∀ (b : A), ⦃ f ⦄ γ (x ,, y) b ⇒ ⦃ g ⦄ γ (x ,, y) (π₁ · a · b)%ca)
         (∀ (b : A), ⦃ g ⦄ γ (x ,, y) b ⇒ ⦃ f ⦄ γ (x ,, y) (π₂ · a · b)%ca))%logic.
  Proof.
    simpl.
    rewrite rz_forces_forall.
    apply maponpaths.
    use funextsec.
    intro x.
    rewrite rz_forces_forall.
    apply maponpaths.
    use funextsec.
    intro y.
    rewrite rz_forces_conj.
    rewrite !rz_forces_impl.
    etrans.
    {
      apply maponpaths_2.
      apply maponpaths.
      use funextsec.
      intro b.
      rewrite !rz_forces_in.
      rewrite !interpret_subst_tm_preorder_tripos.
      rewrite !interpret_pr2_tm_preorder_tripos.
      rewrite !interpret_pr1_tm_preorder_tripos.
      rewrite !interpret_id_tm_preorder_tripos.
      rewrite !interpret_pair_tm_preorder_tripos.
      rewrite !interpret_pr2_tm_preorder_tripos.
      rewrite !interpret_id_tm_preorder_tripos.
      rewrite !PairTm_Subst.
      rewrite !interpret_pair_tm_preorder_tripos.
      rewrite !interpret_subst_tm_preorder_tripos.
      cbn.
      apply idpath.
    }
    etrans.
    {
      do 2 apply maponpaths.
      use funextsec.
      intro b.
      rewrite !rz_forces_in.
      rewrite !interpret_subst_tm_preorder_tripos.
      rewrite !interpret_pr2_tm_preorder_tripos.
      rewrite !interpret_pr1_tm_preorder_tripos.
      rewrite !interpret_id_tm_preorder_tripos.
      rewrite !interpret_pair_tm_preorder_tripos.
      rewrite !interpret_pr2_tm_preorder_tripos.
      rewrite !interpret_id_tm_preorder_tripos.
      rewrite !PairTm_Subst.
      rewrite !interpret_pair_tm_preorder_tripos.
      rewrite !interpret_subst_tm_preorder_tripos.
      cbn.
      apply idpath.
    }
    apply idpath.
  Qed.

  (** * 5. Types whose equality relation is equality in the tripos *)
  Definition rz_eq_type
             (X : TyF hSet)
    : UU
    := ∏ (a : A)
         (Γ : Ty hSet)
         (t₁ t₂ : Tm Γ (TyF_to_Ty hSet X))
         (γ : [ Γ ]),
       (a ⊩_{ γ } (t₁ ~_{ X } t₂))
       =
       (⦃ t₁ ⦄ γ = ⦃ t₂ ⦄ γ)%logic.

  Proposition rz_base_eq_type
              (X : hSet)
    : rz_eq_type (BaseF X).
  Proof.
    intros a Γ t₁ t₂ γ.
    apply rz_base_eq.
  Qed.

  Proposition rz_unit_eq_type
    : rz_eq_type 𝟙%holF.
  Proof.
    intros a Γ t₁ t₂ γ.
    etrans.
    {
      apply rz_unit_eq.
    }
    refine (!_).
    use weqtopathshProp.
    use weqcontrtounit.
    use iscontraprop1.
    {
      apply setproperty.
    }
    apply isapropunit.
  Qed.

  Proposition rz_nat_eq_type
    : rz_eq_type ℕ%holF.
  Proof.
    intros a Γ t₁ t₂ γ.
    apply rz_nat_eq.
  Qed.

  Proposition rz_prod_eq_type
              {X₁ X₂ : TyF hSet}
              (HX₁ : rz_eq_type X₁)
              (HX₂ : rz_eq_type X₂)
    : rz_eq_type (X₁ ×h X₂)%holF.
  Proof.
    intros a Γ t₁ t₂ γ.
    etrans.
    {
      apply rz_prod_eq.
    }
    rewrite HX₁, HX₂.
    rewrite !interpret_pr1_tm_preorder_tripos.
    rewrite !interpret_pr2_tm_preorder_tripos.
    cbn.
    use hPropUnivalence.
    - intros (p & q).
      exact (pathsdirprod p q).
    - intro p.
      split.
      + exact (maponpaths dirprod_pr1 p).
      + exact (maponpaths dirprod_pr2 p).
  Qed.

  (** * 6. The definedness relation *)
  Definition rz_htrue_def
             (X : TyF hSet)
    : UU
    := ∏ (a : A)
         (Γ : Ty hSet)
         (t : Tm Γ (TyF_to_Ty hSet X))
         (γ : [ Γ ]),
       (a ⊩_{ γ } D_{ X } t) = htrue.

  (** ** 6.1. Definedness for base types *)
  Proposition rz_base_def
              {X : hSet}
              (a : A)
              {Γ : Ty hSet}
              (t : Tm Γ (Base X))
              (γ : [ Γ ])
    : (a ⊩_{ γ } D_{ BaseF X } t) = htrue.
  Proof.
    cbn.
    apply idpath.
  Qed.

  Proposition rz_base_htrue_def
              (X : hSet)
    : rz_htrue_def (BaseF X).
  Proof.
    intros a Γ t γ.
    exact (rz_base_def a t γ).
  Qed.

  (** ** 6.2. Definedness for the unit type *)
  Proposition rz_unit_def
              (a : A)
              {Γ : Ty hSet}
              (t : Tm Γ 𝟙%hol)
              (γ : [ Γ ])
    : (a ⊩_{ γ } D_{ 𝟙 } t) = htrue.
  Proof.
    cbn.
    apply idpath.
  Qed.

  Proposition rz_unit_htrue_def
    : rz_htrue_def 𝟙%holF.
  Proof.
    intros a Γ t γ.
    exact (rz_unit_def a t γ).
  Qed.

  (** ** 6.3. Definedness for the natural numbers *)
  Definition rz_is_inductive
             (a : A)
             (n : nat)
    : hProp
    := ∀ (φ : nat → A → hProp)
         (bz : A),
       (φ 0 bz
        ⇒ ∀ (bs : A), (∀ (m : nat) (bm : A), φ m bm ⇒ φ (1 + m) (bs · bm))
        ⇒ φ n (a · bz · bs))%logic.

  Proposition rz_nat_def
              (a : A)
              {Γ : Ty hSet}
              (n : Tm Γ ℕ%hol)
              (γ : [ Γ ])
    : (a ⊩_{ γ } D_{ ℕ } n) = rz_is_inductive a (⦃ n ⦄ γ).
  Proof.
    revert n.
    use setquotunivprop'.
    {
      intro.
      apply isasethProp.
    }
    intro n.
    apply idpath.
  Qed.

  (** ** 6.4. Definedness for binary products *)
  Proposition rz_prod_def
              {X₁ X₂ : TyF hSet}
              (a : A)
              {Γ : Ty hSet}
              (t : Tm Γ (TyF_to_Ty hSet (X₁ ×h X₂)%holF))
              (γ : [ Γ ])
    : (a ⊩_{ γ } D_{ X₁ ×h X₂ } t)
      =
      hconj
        ((π₁ · a)%ca ⊩_{ γ } D_{ X₁ } (π₁ t))
        ((π₂ · a)%ca ⊩_{ γ } D_{ X₂ } (π₂ t)).
  Proof.
    simpl.
    rewrite rz_forces_conj.
    rewrite <- !subst_Form_comp.
    rewrite Pr1Tm_Subst.
    rewrite Pr2Tm_Subst.
    rewrite !Id_SubstTm.
    apply idpath.
  Qed.

  Proposition rz_prod_htrue_def
              {X₁ X₂ : TyF hSet}
              (HX₁ : rz_htrue_def X₁)
              (HX₂ : rz_htrue_def X₂)
    : rz_htrue_def (X₁ ×h X₂)%holF.
  Proof.
    intros a Γ t γ.
    rewrite rz_prod_def.
    rewrite HX₁, HX₂.
    rewrite htrue_hconj.
    apply idpath.
  Qed.
  
  (** ** 6.5. Definedness for power sets *)
  Definition rz_subobject_power_set_def
             {X : TyF hSet}
             (a : A)
             (α : [ TyF_to_Ty hSet X ] → A → hProp)
    : hProp
    := ∀ (x : [ TyF_to_Ty (ty H) X ]) (b : A),
       (α x b
        ⇒
        (a · b ⊩_{ x } D_{ X } (var _)))%logic.

  Definition rz_subobject_power_set_eq
             {X : TyF hSet}
             (a : A)
             (α : [ TyF_to_Ty hSet X ] → A → hProp)
    : hProp
    := ∀ (x y : [ TyF_to_Ty (ty H) X ]) (b₁ : A),
       ((b₁ ⊩_{ x } D_{ X } (var _))
        ⇒ ∀ (b₂ : A),
        (b₂ ⊩_{ x ,, y } (π₁ (var _) ~_{ X } π₂ (var _)))
        ⇒ ∀ (b₃ : A),
        α x b₃
        ⇒ α y (a · b₁ · b₂ · b₃))%logic.  

  Definition rz_subobject_power_set
             {X : TyF hSet}
             (a : A)
             (α : [ TyF_to_Ty hSet X ] → A → hProp)
    : hProp
    := hconj
         (rz_subobject_power_set_def (π₁ · a)%ca α)
         (rz_subobject_power_set_eq (π₂ · a)%ca α).

  Proposition rz_subobject_power_set_to_def
              {X : TyF hSet}
              {a : A}
              {α : [ TyF_to_Ty hSet X ] → A → hProp}
              (p : rz_subobject_power_set a α)
              {x : [ TyF_to_Ty (ty H) X ]}
              {b : A}
              (q : α x b)
    : (π₁ · a · b)%ca ⊩_{ x } D_{ X } (var _).
  Proof.
    exact (pr1 p x b q).
  Qed.

  Proposition rz_subobject_power_set_to_eq
              {X : TyF hSet}
              {a : A}
              {α : [ TyF_to_Ty hSet X ] → A → hProp}
              (p : rz_subobject_power_set a α)
              {x y : [ TyF_to_Ty (ty H) X ]}
              {b₁ b₂ b₃  : A}
              (q₁ : b₁ ⊩_{ x } D_{ X } (var _))
              (q₂ : b₂ ⊩_{ x ,, y } (π₁ (var _) ~_{ X } π₂ (var _)))
              (q₃ : α x b₃)
    : α y (π₂ · a · b₁ · b₂ · b₃)%ca.
  Proof.
    exact (pr2 p x y b₁ q₁ b₂ q₂ b₃ q₃).
  Qed.

  Proposition rz_pow_def
              {Γ : Ty hSet}
              {X : TyF hSet}
              (a : A)
              (α : Tm Γ (TyF_to_Ty hSet (ℙ X)%holF))
              (γ : [ Γ ])
    : (a ⊩_{ γ } D_{ ℙ X } α) = rz_subobject_power_set a (⦃ α ⦄ γ).
  Proof.
    unfold rz_subobject_power_set.
    simpl.
    rewrite rz_forces_conj.
    rewrite !rz_forces_forall.
    use maponpaths_12.
    - unfold rz_subobject_power_set_def.
      apply maponpaths.
      use funextsec.
      intro x.
      simpl.
      rewrite rz_forces_impl.
      apply maponpaths.
      use funextsec.
      intro b.
      rewrite rz_forces_in.
      rewrite Pr1Tm_Subst.
      rewrite Pr2Tm_Subst.
      rewrite !Id_SubstTm.
      rewrite PairPr1Tm.
      rewrite PairPr2Tm.
      rewrite <- subst_Form_comp.
      rewrite Pr2Tm_Subst.
      rewrite !Id_SubstTm.
      rewrite PairPr2Tm.
      rewrite interpret_pr2_tm_preorder_tripos.
      rewrite interpret_id_tm_preorder_tripos.
      rewrite interpret_subst_tm_preorder_tripos.
      apply maponpaths.
      rewrite <- (Id_SubstTm (π₂ (var _))).
      rewrite subst_Form_comp.
      rewrite rz_forces_subst.
      cbn.
      apply idpath.
    - unfold rz_subobject_power_set_eq.
      apply maponpaths.
      use funextsec.
      intro x.
      rewrite rz_forces_forall.
      apply maponpaths.
      use funextsec.
      intro y.
      rewrite rz_forces_impl.
      apply maponpaths.
      use funextsec.
      intro b₁.
      rewrite !PairTm_Subst.
      rewrite !Pr2Tm_Subst.
      rewrite !Id_SubstTm.
      rewrite <- !subst_Form_comp.
      rewrite !Pr2Tm_Subst.
      rewrite !Pr1Tm_Subst.
      rewrite !Id_SubstTm.
      rewrite !PairPr1Tm.
      rewrite !PairPr2Tm.
      rewrite rz_forces_impl.
      etrans.
      {
        apply maponpaths_2.
        rewrite <- (Id_SubstTm (π₂ (π₁ (var _)))).
        rewrite subst_Form_comp.
        rewrite rz_forces_subst.
        rewrite interpret_pr2_tm_preorder_tripos.
        rewrite interpret_pr1_tm_preorder_tripos.
        rewrite interpret_id_tm_preorder_tripos.
        cbn.
        apply idpath.
      }
      do 2 apply maponpaths.
      use funextsec.
      intro b₂.
      use maponpaths_12.
      + unfold tripos_to_topos_tm_eq.
        simpl.
        rewrite !rz_forces_subst.
        rewrite !interpret_pair_tm_preorder_tripos.
        rewrite !interpret_subst_tm_preorder_tripos.
        rewrite !interpret_pr2_tm_preorder_tripos.
        rewrite !interpret_pr1_tm_preorder_tripos.
        rewrite !interpret_id_tm_preorder_tripos.
        cbn ; unfold prodtofuntoprod ; cbn.
        apply idpath.
      + rewrite rz_forces_impl.
        apply maponpaths.
        use funextsec.
        intro b₃.
        rewrite !rz_forces_in.
        rewrite !interpret_pr2_tm_preorder_tripos.
        rewrite interpret_pr1_tm_preorder_tripos.
        rewrite interpret_id_tm_preorder_tripos.
        rewrite !interpret_subst_tm_preorder_tripos.
        rewrite !interpret_pr1_tm_preorder_tripos.
        rewrite !interpret_id_tm_preorder_tripos.
        cbn.
        apply idpath.
  Qed.

  Proposition rz_subobject_power_set_htrue_def
              {X : TyF hSet}
              (HX : rz_htrue_def X)
              (a : A)
              (α : [ TyF_to_Ty hSet X ] → A → hProp)
    : rz_subobject_power_set_def a α = htrue.
  Proof.
    unfold rz_subobject_power_set_def.
    simpl.
    use weqtopathshProp.
    use weqcontrtounit.
    use iscontraprop1.
    {
      apply propproperty.
    }
    intros x b p.
    rewrite HX.
    exact tt.
  Qed.

  Proposition rz_subobject_power_set_def_unit
              (a : A)
              (α : [ TyF_to_Ty hSet 𝟙%holF ] → A → hProp)
    : rz_subobject_power_set_def a α = htrue.
  Proof.
    use rz_subobject_power_set_htrue_def.
    exact rz_unit_htrue_def.
  Qed.

  Proposition rz_subobject_power_set_eq_type
              {X : TyF hSet}
              (HX : rz_eq_type X)
              (α : [ TyF_to_Ty hSet X ] → A → hProp)
              {a : A}
              (p : ∏ (b₁ b₂ b₃ : A), a · b₁ · b₂ · b₃ = b₃)
    : rz_subobject_power_set_eq a α = htrue.
  Proof.
    unfold rz_subobject_power_set_eq.
    use weqtopathshProp.
    use weqcontrtounit.
    use iscontraprop1.
    {
      apply propproperty.
    }
    intros x y b₁ q₁ b₂.
    rewrite HX.
    cbn.
    intros r b₃ q₃.
    rewrite p.
    rewrite <- r.
    exact q₃.
  Qed.    

  Proposition rz_subobject_power_set_eq_unit
              (α : [ TyF_to_Ty hSet 𝟙%holF ] → A → hProp)
              (a : A)
              (p : ∏ (b₁ b₂ b₃ : A), a · b₁ · b₂ · b₃ = b₃)
    : rz_subobject_power_set_eq a α = htrue.
  Proof.
    use rz_subobject_power_set_eq_type.
    - exact rz_unit_eq_type.
    - exact p.
  Qed.
  
  Definition rz_subobject_power_set_unit
             (α : [ TyF_to_Ty hSet 𝟙%holF ] → A → hProp)
    : rz_subobject_power_set (pair · I · (Λ (V 2))) α = htrue.
  Proof.
    unfold rz_subobject_power_set.
    rewrite rz_subobject_power_set_def_unit.
    rewrite htrue_hconj.
    rewrite combinatory_algebra_pr2_pair.
    apply rz_subobject_power_set_eq_unit.
    intros b₁ b₂ b₃.
    etrans.
    {
      do 2 apply maponpaths_2.
      apply lam_term_multiple.
    }
    rewrite !lam_term_multiple.
    rewrite lam_term_single.
    cbn.
    apply idpath.
  Qed.

  (** ** 6.6. Definedness for function types *)
  Definition rz_is_fun_dom
             {X₁ X₂ : TyF hSet}
             (a : A)
             (f : [ TyF_to_Ty hSet X₁ ×h TyF_to_Ty hSet X₂ ] → A → hProp)
    : hProp
    := ∀ (x : [ TyF_to_Ty (ty H) X₁ ])
         (y : [ TyF_to_Ty (ty H) X₂ ])
         (b : A),
       (f (x ,, y) b
        ⇒
        (a · b ⊩_{ x } D_{ X₁ } (var _)))%logic.

  Definition rz_is_fun_cod
             {X₁ X₂ : TyF hSet}
             (a : A)
             (f : [ TyF_to_Ty hSet X₁ ×h TyF_to_Ty hSet X₂ ] → A → hProp)
    : hProp
    := ∀ (x : [ TyF_to_Ty (ty H) X₁ ])
         (y : [ TyF_to_Ty (ty H) X₂ ])
         (b : A),
       (f (x ,, y) b
        ⇒
        (a · b ⊩_{ y } D_{ X₂ } (var _)))%logic.

  Definition rz_is_fun_eq
             {X₁ X₂ : TyF hSet}
             (a : A)
             (f : [ TyF_to_Ty hSet X₁ ×h TyF_to_Ty hSet X₂ ] → A → hProp)
    : hProp
    := ∀ (x₁ x₂ : [ TyF_to_Ty (ty H) X₁ ])
         (y₁ y₂ : [ TyF_to_Ty (ty H) X₂ ])
         (b₁ : A),
       ((b₁ ⊩_{ x₁ } D_{ X₁ } (var _))
        ⇒ ∀ (b₂ : A),
        (b₂ ⊩_{ x₁ ,, x₂ } (π₁ (var _) ~_{ X₁ } π₂ (var _)))
        ⇒ ∀ (b₃ : A),
        (b₃ ⊩_{ y₁ } D_{ X₂ } (var _))
        ⇒ ∀ (b₄ : A),
        (b₄ ⊩_{ y₁ ,, y₂ } (π₁ (var _) ~_{ X₂ } π₂ (var _)))
        ⇒ ∀ (b₅ : A),
        f (x₁ ,, y₁) b₅ ⇒ f (x₂ ,, y₂) (a · b₁ · b₂ · b₃ · b₄ · b₅))%logic.
  
  Definition rz_is_fun_unique
             {X₁ X₂ : TyF hSet}
             (a : A)
             (f : [ TyF_to_Ty hSet X₁ ×h TyF_to_Ty hSet X₂ ] → A → hProp)
    : hProp
    := ∀ (x : [ TyF_to_Ty (ty H) X₁ ])
         (y₁ y₂ : [ TyF_to_Ty (ty H) X₂ ])
         (b₁ : A),
       (f (x ,, y₁) b₁
        ⇒ ∀ (b₂ : A),
        f (x ,, y₂) b₂
        ⇒ hconj
            ((π₁ · (a · b₁ · b₂))%ca ⊩_{ y₁ } D_{ X₂ } (var _))
            ((π₂ · (a · b₁ · b₂))%ca ⊩_{ y₁ ,, y₂ } (π₁ (var _) ~_{ X₂ } π₂ (var _))))%logic.
    
  Definition rz_is_fun_im
             {X₁ X₂ : TyF hSet}
             (a : A)
             (f : [ TyF_to_Ty hSet X₁ ×h TyF_to_Ty hSet X₂ ] → A → hProp)
    : hProp
    := ∀ (x : [ TyF_to_Ty (ty H) X₁ ])
         (b : A),
       ((b ⊩_{ x } D_{ X₁ } (var _))
        ⇒ ∃ (y : [ TyF_to_Ty (ty H) X₂ ]), f (x ,, y) (a · b))%logic.

  Definition rz_is_fun
             {X₁ X₂ : TyF hSet}
             (a : A)
             (f : [ TyF_to_Ty hSet X₁ ×h TyF_to_Ty hSet X₂ ] → A → hProp)
    : hProp
    := hconj
         (hconj
            (hconj
               (hconj
                  (rz_is_fun_dom (π₁ · a)%ca f)
                  (rz_is_fun_cod (π₁ · (π₂ · a))%ca f))
               (rz_is_fun_eq (π₁ · (π₂ · (π₂ · a)))%ca f))
            (rz_is_fun_unique (π₁ · (π₂ · (π₂ · (π₂ · a))))%ca f))
         (rz_is_fun_im (π₂ · (π₂ · (π₂ · (π₂ · a))))%ca f).


  Proposition rz_fun_dom_eq
              {Γ : Ty hSet}
              {X₁ X₂ : TyF hSet}
              (a : A)
              (f : Tm Γ (TyF_to_Ty hSet (X₁ ⟶ X₂)%holF))
              (γ : [ Γ ])
    : (a ⊩_{ γ } (dom_defined_function_Form (ty H) X₂ (tripos_to_topos_def (ty H) X₁)) [ f ])
      =
      rz_is_fun_dom a (⦃ f ⦄ γ).
  Proof.
    simpl.
    unfold rz_is_fun_dom.
    rewrite rz_forces_forall.
    apply maponpaths.
    use funextsec.
    intro x.
    rewrite rz_forces_forall.
    apply maponpaths.
    use funextsec.
    intro y.
    rewrite rz_forces_impl.
    apply maponpaths.
    use funextsec.
    intro b.
    rewrite !rz_forces_in.
    rewrite !rz_forces_subst.
    rewrite !Pr1Tm_Subst.
    rewrite Id_SubstTm.
    rewrite PairPr1Tm.
    rewrite !PairTm_Subst.
    rewrite !Pr2Tm_Subst.
    rewrite PairPr1Tm.
    rewrite <- CompSubstTm.
    rewrite !Pr1Tm_Subst.
    rewrite !Id_SubstTm.
    rewrite PairPr1Tm.
    rewrite !PairPr2Tm.
    rewrite !interpret_subst_tm_preorder_tripos.
    rewrite !interpret_pr1_tm_preorder_tripos.
    rewrite !interpret_id_tm_preorder_tripos.
    rewrite !interpret_pair_tm_preorder_tripos.
    rewrite !interpret_pr2_tm_preorder_tripos.
    rewrite !interpret_pr1_tm_preorder_tripos.
    rewrite !interpret_id_tm_preorder_tripos.
    cbn ; unfold prodtofuntoprod ; cbn.
    apply idpath.
  Qed.

  Proposition rz_fun_cod_eq
              {Γ : Ty hSet}
              {X₁ X₂ : TyF hSet}
              (a : A)
              (f : Tm Γ (TyF_to_Ty hSet (X₁ ⟶ X₂)%holF))
              (γ : [ Γ ])
    : (a ⊩_{ γ } (cod_defined_function_Form (ty H) X₁ (tripos_to_topos_def (ty H) X₂)) [ f ])
      =
      rz_is_fun_cod a (⦃ f ⦄ γ).
  Proof.
    simpl.
    unfold rz_is_fun_cod.
    rewrite rz_forces_forall.
    apply maponpaths.
    use funextsec.
    intro x.
    rewrite rz_forces_forall.
    apply maponpaths.
    use funextsec.
    intro y.
    rewrite rz_forces_impl.
    apply maponpaths.
    use funextsec.
    intro b.
    rewrite !rz_forces_in.
    rewrite !rz_forces_subst.
    rewrite !Pr1Tm_Subst.
    rewrite Id_SubstTm.
    rewrite PairPr1Tm.
    rewrite !PairTm_Subst.
    rewrite !Pr2Tm_Subst.
    rewrite PairPr1Tm.
    rewrite <- CompSubstTm.
    rewrite !Pr1Tm_Subst.
    rewrite !Id_SubstTm.
    rewrite PairPr1Tm.
    rewrite !PairPr2Tm.
    rewrite !interpret_subst_tm_preorder_tripos.
    rewrite !interpret_pr1_tm_preorder_tripos.
    rewrite !interpret_id_tm_preorder_tripos.
    rewrite !interpret_pair_tm_preorder_tripos.
    rewrite !interpret_pr2_tm_preorder_tripos.
    rewrite !interpret_pr1_tm_preorder_tripos.
    rewrite !interpret_id_tm_preorder_tripos.
    cbn ; unfold prodtofuntoprod ; cbn.
    apply idpath.
  Qed.

  Proposition rz_fun_eq_eq
              {Γ : Ty hSet}
              {X₁ X₂ : TyF hSet}
              (a : A)
              (f : Tm Γ (TyF_to_Ty hSet (X₁ ⟶ X₂)%holF))
              (γ : [ Γ ])
    : (a ⊩_{ γ } (eq_defined_function_Form
                    (ty H)
                    (tripos_to_topos_def (ty H) X₁)
                    (tripos_to_topos_def (ty H) X₂)) [ f ])
      =
      rz_is_fun_eq a (⦃ f ⦄ γ).
  Proof.
    simpl.
    unfold rz_is_fun_eq.
    rewrite rz_forces_forall.
    apply maponpaths.
    use funextsec.
    intro x₁.
    rewrite rz_forces_forall.
    apply maponpaths.
    use funextsec.
    intro x₂.
    rewrite rz_forces_forall.
    apply maponpaths.
    use funextsec.
    intro y₁.
    rewrite rz_forces_forall.
    apply maponpaths.
    use funextsec.
    intro y₂.
    rewrite rz_forces_impl.
    apply maponpaths.
    use funextsec.
    intro b₁.
    etrans.
    {
      apply maponpaths_2.
      rewrite <- subst_Form_comp.
      rewrite !Pr2Tm_Subst.
      rewrite !Pr1Tm_Subst.
      rewrite Id_SubstTm.
      rewrite PairPr1Tm.
      rewrite !PairTm_Subst.
      rewrite !Pr2Tm_Subst.
      rewrite !Id_SubstTm.
      rewrite !PairPr1Tm.
      rewrite PairPr2Tm.
      rewrite !Pr1Tm_Subst.
      rewrite Id_SubstTm.
      rewrite !Pr1Tm_Subst.
      rewrite Id_SubstTm.
      apply idpath.
    }
    apply maponpaths_12.
    {
      rewrite <- (Id_SubstTm (π₂ (π₁ (π₁ (π₁ (var _)))))).
      rewrite subst_Form_comp.
      rewrite rz_forces_subst.
      cbn.
      apply idpath.
    }
    rewrite rz_forces_impl.
    apply maponpaths.
    use funextsec.
    intro b₂.
    etrans.
    {
      apply maponpaths_2.
      unfold tripos_to_topos_tm_eq.
      rewrite <- subst_Form_comp.
      rewrite !PairTm_Subst.
      rewrite !Pr2Tm_Subst.
      rewrite !Pr1Tm_Subst.
      rewrite !Id_SubstTm.
      rewrite !PairPr1Tm.
      rewrite !PairPr2Tm.
      rewrite !Pr1Tm_Subst.
      rewrite !Id_SubstTm.
      rewrite !Pr1Tm_Subst.
      rewrite !Id_SubstTm.
      apply idpath.
    }
    apply maponpaths_12.
    {
      rewrite !rz_forces_subst.
      apply idpath.
    }
    rewrite rz_forces_impl.
    apply maponpaths.
    use funextsec.
    intro b₃.
    etrans.
    {
      apply maponpaths_2.
      rewrite <- subst_Form_comp.
      rewrite !Pr2Tm_Subst.
      rewrite !Pr1Tm_Subst.
      rewrite Id_SubstTm.
      rewrite PairPr1Tm.
      rewrite !PairTm_Subst.
      rewrite !Pr2Tm_Subst.
      rewrite !Id_SubstTm.
      rewrite !PairPr2Tm.
      apply idpath.
    }
    apply maponpaths_12.
    {
      rewrite <- (Id_SubstTm (π₂ (π₁ (var _)))).
      rewrite subst_Form_comp.
      rewrite rz_forces_subst.
      cbn.
      apply idpath.
    }
    rewrite rz_forces_impl.
    apply maponpaths.
    use funextsec.
    intro b₄.
    etrans.
    {
      apply maponpaths_2.
      unfold tripos_to_topos_tm_eq.
      rewrite <- subst_Form_comp.
      rewrite !PairTm_Subst.
      rewrite !Pr2Tm_Subst.
      rewrite !Pr1Tm_Subst.
      rewrite !Id_SubstTm.
      rewrite !PairPr1Tm.
      rewrite !PairPr2Tm.
      apply idpath.
    }
    apply maponpaths_12.
    {
      rewrite !rz_forces_subst.
      apply idpath.
    }
    rewrite rz_forces_impl.
    apply maponpaths.
    use funextsec.
    intro b₅.
    rewrite !rz_forces_in.
    rewrite !PairTm_Subst.
    rewrite !Pr2Tm_Subst.
    rewrite !Pr1Tm_Subst.
    rewrite !Id_SubstTm.
    rewrite !PairPr1Tm.
    rewrite !PairPr2Tm.
    rewrite !Pr1Tm_Subst.
    rewrite !Id_SubstTm.
    rewrite !Pr1Tm_Subst.
    rewrite !Id_SubstTm.
    rewrite !interpret_subst_tm_preorder_tripos.
    rewrite !interpret_pr1_tm_preorder_tripos.
    rewrite !interpret_id_tm_preorder_tripos.
    rewrite !interpret_pair_tm_preorder_tripos.
    rewrite !interpret_pr2_tm_preorder_tripos.
    rewrite !interpret_pr1_tm_preorder_tripos.
    rewrite !interpret_id_tm_preorder_tripos.
    cbn ; unfold prodtofuntoprod ; cbn.
    apply idpath.
  Qed.

  Proposition rz_fun_unique_eq
              {Γ : Ty hSet}
              {X₁ X₂ : TyF hSet}
              (a : A)
              (f : Tm Γ (TyF_to_Ty hSet (X₁ ⟶ X₂)%holF))
              (γ : [ Γ ])
    : (a ⊩_{ γ } (unique_im_function_Form (ty H) X₁ (tripos_to_topos_def (ty H) X₂)) [ f ])
      =
      rz_is_fun_unique a (⦃ f ⦄ γ).
  Proof.
    simpl.
    unfold rz_is_fun_unique.
    rewrite rz_forces_forall.
    apply maponpaths.
    use funextsec.
    intro x.
    rewrite rz_forces_forall.
    apply maponpaths.
    use funextsec.
    intro y₁.
    rewrite rz_forces_forall.
    apply maponpaths.
    use funextsec.
    intro y₂.
    rewrite rz_forces_impl.
    apply maponpaths.
    use funextsec.
    intro b₁.
    rewrite rz_forces_in.
    etrans.
    {
      apply maponpaths_2.
      rewrite !Pr1Tm_Subst.
      rewrite Id_SubstTm.
      rewrite PairPr1Tm.
      rewrite !PairTm_Subst.
      rewrite !PairPr1Tm.
      rewrite <- !CompSubstTm.
      rewrite !Pr1Tm_Subst.
      rewrite !Id_SubstTm.
      rewrite !Pr2Tm_Subst.
      rewrite !Pr1Tm_Subst.
      rewrite !Id_SubstTm.
      rewrite !PairPr1Tm.
      rewrite !PairPr2Tm.
      rewrite !interpret_subst_tm_preorder_tripos.
      rewrite !interpret_pr1_tm_preorder_tripos.
      rewrite !interpret_id_tm_preorder_tripos.
      rewrite !interpret_pair_tm_preorder_tripos.
      rewrite !interpret_pr2_tm_preorder_tripos.
      rewrite !interpret_pr1_tm_preorder_tripos.
      rewrite !interpret_id_tm_preorder_tripos.
      cbn ; unfold prodtofuntoprod ; cbn.
      apply idpath.
    }
    apply maponpaths.
    rewrite rz_forces_impl.
    apply maponpaths.
    use funextsec.
    intro b₂.
    rewrite rz_forces_in.
    etrans.
    {
      apply maponpaths_2.
      rewrite !Pr1Tm_Subst.
      rewrite Id_SubstTm.
      rewrite PairPr1Tm.
      rewrite !PairTm_Subst.
      rewrite !PairPr1Tm.
      rewrite <- !CompSubstTm.
      rewrite !Pr1Tm_Subst.
      rewrite !Id_SubstTm.
      rewrite !Pr2Tm_Subst.
      rewrite !Pr1Tm_Subst.
      rewrite !Id_SubstTm.
      rewrite !PairPr1Tm.
      rewrite !PairPr2Tm.
      rewrite !interpret_subst_tm_preorder_tripos.
      rewrite !interpret_pr1_tm_preorder_tripos.
      rewrite !interpret_id_tm_preorder_tripos.
      rewrite !interpret_pair_tm_preorder_tripos.
      rewrite !interpret_pr2_tm_preorder_tripos.
      rewrite !interpret_pr1_tm_preorder_tripos.
      rewrite !interpret_id_tm_preorder_tripos.
      cbn ; unfold prodtofuntoprod ; cbn.
      apply idpath.
    }
    apply maponpaths.
    rewrite rz_forces_conj.
    unfold tripos_to_topos_tm_eq.
    rewrite <- !subst_Form_comp.
    rewrite !PairTm_Subst.
    rewrite !Pr2Tm_Subst.
    rewrite !Id_SubstTm.
    rewrite !Pr1Tm_Subst.
    rewrite !Id_SubstTm.
    rewrite PairPr1Tm.
    rewrite !PairPr2Tm.
    apply maponpaths_12.
    - rewrite <- (Id_SubstTm (π₂ (π₁ (var _)))).
      rewrite subst_Form_comp.
      rewrite rz_forces_subst.
      cbn.
      apply idpath.
    - rewrite !rz_forces_subst.
      cbn ; unfold prodtofuntoprod ; cbn.
      apply idpath.
  Qed.

  Proposition rz_fun_im_eq
              {Γ : Ty hSet}
              {X₁ X₂ : TyF hSet}
              (a : A)
              (f : Tm Γ (TyF_to_Ty hSet (X₁ ⟶ X₂)%holF))
              (γ : [ Γ ])
    : (a ⊩_{ γ } (im_exist_function_Form (ty H) X₂ (tripos_to_topos_def (ty H) X₁)) [ f ])
      =
      rz_is_fun_im a (⦃ f ⦄ γ).
  Proof.
    simpl.
    unfold rz_is_fun_im.
    rewrite rz_forces_forall.
    apply maponpaths.
    use funextsec.
    intro x.
    rewrite rz_forces_impl.
    apply maponpaths.
    use funextsec.
    intro b.
    etrans.
    {
      apply maponpaths_2.
      rewrite <- !subst_Form_comp.
      rewrite !Pr2Tm_Subst.
      rewrite Id_SubstTm.
      rewrite PairPr2Tm.
      apply idpath.
    }
    apply maponpaths_12.
    - rewrite <- (Id_SubstTm (π₂ (var _))).
      rewrite subst_Form_comp.
      rewrite rz_forces_subst.
      cbn.
      apply idpath.
    - rewrite rz_forces_exists.
      do 2 apply maponpaths.
      use funextsec.
      intro y.
      rewrite rz_forces_in.
      rewrite !PairTm_Subst.
      rewrite !Pr2Tm_Subst.
      rewrite !Pr1Tm_Subst.
      rewrite !Id_SubstTm.
      rewrite !PairPr2Tm.
      rewrite !Pr1Tm_Subst.
      rewrite !Id_SubstTm.
      rewrite !PairPr1Tm.
      rewrite !PairPr2Tm.
      rewrite <- !CompSubstTm.
      rewrite !Pr1Tm_Subst.
      rewrite !Id_SubstTm.
      rewrite !interpret_subst_tm_preorder_tripos.
      rewrite !interpret_pr1_tm_preorder_tripos.
      rewrite !interpret_id_tm_preorder_tripos.
      rewrite !interpret_pair_tm_preorder_tripos.
      rewrite !interpret_pr2_tm_preorder_tripos.
      rewrite !interpret_pr1_tm_preorder_tripos.
      rewrite !interpret_id_tm_preorder_tripos.
      cbn ; unfold prodtofuntoprod ; cbn.
      apply idpath.
  Qed.

  #[local] Opaque dom_defined_function_Form
    cod_defined_function_Form
    eq_defined_function_Form
    unique_im_function_Form
    im_exist_function_Form.
  
  Proposition rz_fun_def
              {Γ : Ty hSet}
              {X₁ X₂ : TyF hSet}
              (a : A)
              (f : Tm Γ (TyF_to_Ty hSet (X₁ ⟶ X₂)%holF))
              (γ : [ Γ ])
    : (a ⊩_{ γ } (tripos_to_topos_def (ty H) (X₁ ⟶ X₂)%holF) [ f ])
      =
      rz_is_fun a (⦃ f ⦄ γ).
  Proof.
    unfold rz_is_fun.
    simpl.
    rewrite !rz_forces_conj.
    rewrite !isassoc_hconj.
    refine (!_).
    etrans.
    {
      apply maponpaths_2.
      exact (!(rz_fun_dom_eq _ _ _)).
    }
    apply maponpaths.
    etrans.
    {
      apply maponpaths_2.
      exact (!(rz_fun_cod_eq _ _ _)).
    }
    apply maponpaths.
    etrans.
    {
      apply maponpaths_2.
      exact (!(rz_fun_eq_eq _ _ _)).
    }
    apply maponpaths.
    etrans.
    {
      apply maponpaths_2.
      exact (!(rz_fun_unique_eq _ _ _)).
    }
    apply maponpaths.
    exact (!(rz_fun_im_eq _ _ _)).
  Qed.

  (** * 7. Special instances for function types *)
  Proposition rz_is_fun_dom_htrue_def
              {X₁ X₂ : TyF hSet}
              (HX : rz_htrue_def X₁)
              (a : A)
              (f : [ TyF_to_Ty hSet X₁ ×h TyF_to_Ty hSet X₂ ] → A → hProp)
    : rz_is_fun_dom a f.
  Proof.
    intros x y b p.
    rewrite HX.
    exact tt.
  Qed.

  Proposition rz_is_fun_cod_htrue_def
              {X₁ X₂ : TyF hSet}
              (HX : rz_htrue_def X₂)
              (a : A)
              (f : [ TyF_to_Ty hSet X₁ ×h TyF_to_Ty hSet X₂ ] → A → hProp)
    : rz_is_fun_cod a f.
  Proof.
    intros x y b p.
    rewrite HX.
    exact tt.
  Qed.

  Proposition rz_is_fun_eq_eq_type
              {X₁ X₂ : TyF hSet}
              (HX₁ : rz_eq_type X₁)
              (HX₂ : rz_eq_type X₂)
              (a : A)
              (f : [ TyF_to_Ty hSet X₁ ×h TyF_to_Ty hSet X₂ ] → A → hProp)
              (eq : ∏ (b₁ b₂ b₃ b₄ b₅ : A), a · b₁ · b₂ · b₃ · b₄ · b₅ = b₅)
    : rz_is_fun_eq a f.
  Proof.
    intros x₁ x₂ y₁ y₂ b₁ p₁ b₂.
    rewrite HX₁.
    intros q b₃ p₂ b₄.
    rewrite HX₂.
    intros r b₅ p₃.
    cbn in q, r.
    induction q, r.
    rewrite eq.
    exact p₃.
  Qed.

  (** * 8. Translation of some axioms to the realizability tripos *)
  Proposition rz_hold_Form
              {Γ : TyF hSet}
              (a : A)
              (γ : [ TyF_to_Ty hSet Γ ])
              (t : TmF Γ (ℙ 𝟙)%holF)
    : (a ⊩_{ γ } (tripos_to_topos_Form _ ((hold_Form _) [ t ])%holF))
      =
      ⦃ TmF_to_Tm _ t ⦄ γ tt a.
  Proof.
    cbn.
    rewrite rz_forces_in.
    rewrite !TmF_to_Tm_subst.
    rewrite TmF_to_Tm_var.
    rewrite TmF_to_Tm_TT.
    rewrite !interpret_subst_tm_preorder_tripos.
    rewrite !interpret_id_tm_preorder_tripos.
    cbn.
    apply idpath.
  Qed.

  Definition rz_decidable
             {X : TyF hSet}
             (a : A)
             (φ : [ TyF_to_Ty hSet X ] → A → hProp)
    : hProp
    := ∀ (x : [ TyF_to_Ty hSet X ]) (b : A),
      himpl
        (b ⊩_{ x } D_{ X } (var _))
        (hdisj
           (hconj
              (K = (π₁ · (a · b))%ca)%logic
              (φ x (π₂ · (a · b))%ca))
           (hconj
              (K* = (π₁ · (a · b))%ca)%logic
              (∀ (c : A), φ x c ⇒ hfalse)%logic)).
  
  Proposition rz_decidable_Form
              {Γ X : TyF hSet}
              (a : A)
              (γ : [ TyF_to_Ty hSet Γ ])
              (φ : TmF Γ (ℙ X)%holF)
    : (a ⊩_{ γ } (tripos_to_topos_Form _ ((decidable_Form _ X) [ φ ])%holF))
      =
      rz_decidable a (⦃ TmF_to_Tm _ φ ⦄ γ).
  Proof.
    unfold rz_decidable.
    etrans.
    {
      simpl.
      rewrite rz_forces_forall.
      apply idpath.
    }
    apply maponpaths.
    use funextsec.
    intro x.
    rewrite rz_forces_impl.
    apply maponpaths.
    use funextsec.
    intro b.
    etrans.
    {
      apply maponpaths_2.
      rewrite <- (Id_SubstTm (π₂ (var _))).
      rewrite subst_Form_comp.
      rewrite rz_forces_subst.
      cbn.
      apply idpath.
    }
    apply maponpaths.
    rewrite rz_forces_disj.
    rewrite !rz_forces_in.
    use maponpaths_12.
    - do 2 apply maponpaths.
      rewrite Pr1TmF_SubstF.
      rewrite Pr2TmF_SubstF.
      rewrite !IdF_SubstTmF.
      rewrite PairPr1TmF.
      rewrite PairPr2TmF.
      rewrite TmF_to_Tm_subst.
      rewrite !interpret_subst_tm_preorder_tripos.
      cbn.
      apply idpath.
    - do 2 apply maponpaths.
      rewrite rz_forces_impl.
      apply maponpaths.
      use funextsec.
      intro c.
      rewrite rz_forces_in.
      rewrite rz_forces_bot.
      apply maponpaths_2.
      rewrite Pr1TmF_SubstF.
      rewrite Pr2TmF_SubstF.
      rewrite !IdF_SubstTmF.
      rewrite PairPr1TmF.
      rewrite PairPr2TmF.
      rewrite TmF_to_Tm_subst.
      rewrite !interpret_subst_tm_preorder_tripos.
      cbn.
      apply idpath.
  Qed.

  Definition rz_witnessed
             {X : TyF hSet}
             (a : A)
             (φ : [ TyF_to_Ty hSet X ] → A → hProp)
    : hProp
    := ∃ (x : [ TyF_to_Ty hSet X ]),
       hconj
         ((π₁ · a)%ca ⊩_{ x } (D_{ X } (var _)))
         (φ x (π₂ · a)%ca).
    
  Proposition rz_witnessed_Form
              {Γ X : TyF hSet}
              (a : A)
              (γ : [ TyF_to_Ty hSet Γ ])
              (φ : TmF Γ (ℙ X)%holF)
    : (a ⊩_{ γ } (tripos_to_topos_Form _ ((witnessed_Form _ X) [ φ ])%holF))
      =
      rz_witnessed a (⦃ TmF_to_Tm _ φ ⦄ γ).
  Proof.
    unfold rz_witnessed.
    simpl.
    rewrite rz_forces_exists.
    do 2 apply maponpaths.
    use funextsec.
    intro x.
    rewrite rz_forces_conj.
    use maponpaths_12.
    - rewrite <- (Id_SubstTm (π₂ (var _))).
      rewrite subst_Form_comp.
      rewrite rz_forces_subst.
      cbn.
      apply idpath.
    - rewrite rz_forces_in.
      rewrite Pr1TmF_SubstF.
      rewrite Pr2TmF_SubstF.
      rewrite !IdF_SubstTmF.
      rewrite PairPr1TmF.
      rewrite PairPr2TmF.
      rewrite TmF_to_Tm_subst.
      rewrite !interpret_subst_tm_preorder_tripos.
      cbn.
      apply idpath.
  Qed.

  #[local] Opaque is_inductive_Form rz_is_inductive.
  
  Definition rz_total_rel
             {X : hSet}
             (a : A)
             (φ : nat × X → A → hProp)
    : hProp
    := ∀ (n : nat) (b : A),
       (rz_is_inductive b n
        ⇒
        ∃ (x : X), (φ (n ,, x) (π₂ · (a · b))%ca))%logic.
  
  Proposition rz_total_rel_Form
              {Γ : TyF hSet}
              {X : hSet}
              (a : A)
              (γ : [ TyF_to_Ty hSet Γ ])
              (φ : TmF Γ (ℙ (ℕ ×h BaseF X))%holF)
    : (a ⊩_{ γ } (tripos_to_topos_Form _ ((total_rel_Form _) [ φ ])%holF))
      =
      rz_total_rel a (⦃ TmF_to_Tm _ φ ⦄ γ).
  Proof.
    unfold rz_total_rel.
    simpl.
    rewrite rz_forces_forall.
    apply maponpaths.
    use funextsec.
    intro n.
    rewrite rz_forces_impl.
    apply maponpaths.
    use funextsec.
    intro b.
    rewrite rz_nat_def.
    apply maponpaths.
    rewrite rz_forces_exists.
    do 2 apply maponpaths.
    use funextsec.
    intro x.
    rewrite rz_forces_conj.
    rewrite rz_forces_top.
    rewrite htrue_hconj.
    rewrite rz_forces_in.
    rewrite !PairTmF_SubstF.
    rewrite !Pr2TmF_SubstF.
    rewrite !Pr1TmF_SubstF.
    rewrite !IdF_SubstTmF.
    rewrite !PairPr1TmF.
    rewrite !PairPr2TmF.
    rewrite !TmF_to_Tm_subst.
    rewrite !interpret_subst_tm_preorder_tripos.
    cbn ; unfold prodtofuntoprod ; cbn.
    apply idpath.
  Qed.

  Definition rz_agrees_rel
             {X : hSet}
             (a : A)
             (φ ψ : nat × X → A → hProp)
    : hProp
    := ∀ (n : nat) (b₁ : A),
       (rz_is_inductive b₁ n
        ⇒ ∀ (x : X) (b₂ : A) (b₃ : A),
        ψ (n ,, x) b₃
        ⇒ φ (n ,, x) (a · b₁ · b₂ · b₃))%logic.
    
  Proposition rz_agrees_rel_Form
              {Γ : TyF hSet}
              {X : hSet}
              (a : A)
              (γ : [ TyF_to_Ty hSet Γ ])
              (φ : TmF Γ (ℙ (ℕ ×h BaseF X) ×h ℕ ⟶ BaseF X)%holF)
    : (a ⊩_{ γ } (tripos_to_topos_Form _ ((agrees_rel_Form _ X) [ φ ])%holF))
      =
      rz_agrees_rel a (pr1 (⦃ TmF_to_Tm _ φ ⦄ γ)) (pr2 (⦃ TmF_to_Tm _ φ ⦄ γ)).
  Proof.
    unfold rz_agrees_rel.
    simpl.
    rewrite rz_forces_forall.
    apply maponpaths.
    use funextsec.
    intro n.
    rewrite rz_forces_impl.
    apply maponpaths.
    use funextsec.
    intro b₁.
    rewrite rz_nat_def.
    apply maponpaths.
    rewrite rz_forces_forall.
    apply maponpaths.
    use funextsec.
    intro x.
    rewrite rz_forces_impl.
    apply maponpaths.
    use funextsec.
    intro b₂.
    rewrite rz_forces_top.
    rewrite htrue_himpl.
    rewrite rz_forces_impl.
    apply maponpaths.
    use funextsec.
    intro b₃.
    rewrite !rz_forces_in.
    rewrite !PairTmF_SubstF.
    rewrite !Pr2TmF_SubstF.
    rewrite !Pr1TmF_SubstF.
    rewrite !IdF_SubstTmF.
    rewrite !PairPr1TmF.
    rewrite !PairPr2TmF.
    rewrite <- !CompSubstTmF.
    rewrite !Pr1TmF_SubstF.
    rewrite !IdF_SubstTmF.
    rewrite !TmF_to_Tm_pr2.
    rewrite !TmF_to_Tm_pr1.
    rewrite !TmF_to_Tm_var.
    rewrite TmF_to_Tm_subst.
    rewrite !TmF_to_Tm_pr1.
    rewrite !TmF_to_Tm_pair.
    rewrite !TmF_to_Tm_pr2.
    rewrite !TmF_to_Tm_pr1.
    rewrite !TmF_to_Tm_var.
    rewrite !interpret_pair_tm_preorder_tripos.
    rewrite !interpret_pr2_tm_preorder_tripos.
    rewrite !interpret_pr1_tm_preorder_tripos.
    rewrite interpret_id_tm_preorder_tripos.
    rewrite interpret_subst_tm_preorder_tripos.
    rewrite !interpret_pr1_tm_preorder_tripos.
    rewrite interpret_id_tm_preorder_tripos.
    cbn ; unfold prodtofuntoprod ; cbn.
    apply idpath.
  Qed.
End RealizabilityHOL.
