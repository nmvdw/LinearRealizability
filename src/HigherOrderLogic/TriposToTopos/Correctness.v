(**

 The correctness of the translation of the internal logic of tripos-to-topos

 Our goal is to study the internal logic of the tripos-to-topos construction. We gave two
 versions of higher-order logic:
 1. An 'impoverished version' of higher-order logic. While this version has the usual type
    formers (power set and ℕ), it lacks function types and the induction axiom. This version
    can be interpreted in any (weak) tripos with natural numbers (that do not necessarily
    satisfy induction).
 2. A 'richer version' of higher-order logic. In this version, one has function types and
    an induction axiom. This version can be interpreted in any elementary topos with a
    natural numbers object.
 We gave a translation from the richer version to the impoverished version. The purpose of
 this translation is to translate statements in the internal language of the tripos-to-topos
 construction back to the tripos that one started with. In this file, we prove that this
 interpretation is correct. Specifically, we prove soundness ([tripos_to_topos_soundness]),
 which says that a statement holds in the tripos-to-topos construction if the translated
 statement holds in the tripos, and we prove completeness ([tripos_to_topos_completeness]).
 Hence, a statement holds in the tripos-to-topos construction if and only if the translated
 statement holds in the tripos that one started with.

 The key step of the proof is the relating the translation of definedness and equality with
 the corresponding partial equivalence relation ([interpret_tripos_to_topos_def_eq]). Most
 of the proof is equational reasoning and relating the translated statements back to the
 original ones.

 Content
 1. Computational lemma
 2. Interpretation of substitution
 3. Interpretation of inductive natural numbers
 4. Interpretation of subobjects
 5. Interpretation of functions
 6. Interpretation of definedness
 7. Interpretation of terms
 8. Interpretation of provability

 *)
Require Import UniMath.MoreFoundations.All.
Require Import UniMath.CategoryTheory.Core.Prelude.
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
Require Import HigherOrderLogic.TriposToTopos.Interpretation.

Local Open Scope cat.

Section TriposToToposHOL.
  Context (H : weak_tripos_with_nats).

  Let N : first_order_hyperdoctrine_nats H
    := nats_of_weak_tripos_with_nats H.

  Local Open Scope hd.

  Let B : UU := ty H.
  Let I : B → ty H := λ x, x.

  Local Notation "'V'" := (tm_var _) (only printing).

  (** * 1. Computational lemma *)
  Proposition interpret_TmF_to_Tm_weak_tripos_pair
              {Γ A₁ A₂ : TyF B}
              (t₁ : TmF Γ A₁)
              (t₂ : TmF Γ A₂)
    : interpret_tm_weak_tripos H I ⟨ TmF_to_Tm H t₁ , TmF_to_Tm H t₂ ⟩%hol
      =
      ⟨ interpret_tm_weak_tripos H I (TmF_to_Tm H t₁)
        ,
        interpret_tm_weak_tripos H I (TmF_to_Tm H t₂) ⟩%hd.
  Proof.
    revert t₁.
    use setquotunivprop'.
    {
      intro.
      apply homset_property.
    }
    intro t₁.
    revert t₂.
    use setquotunivprop'.
    {
      intro.
      apply homset_property.
    }
    intro t₂.
    simpl.
    apply idpath.
  Qed.

  (** * 2. Interpretation of substitution *)
  Proposition interpret_weak_tripos_to_topos_subst_Form
              {Γ₁ Γ₂ : Ty B}
              (s : Tm Γ₁ Γ₂)
              (φ : Form Γ₂)
    : interpret_form_weak_tripos H I (subst_Form s φ)
      =
      (interpret_form_weak_tripos H I φ) [ interpret_tm_weak_tripos H I s ].
  Proof.
    revert Γ₁ s.
    induction φ as [ Γ | Γ
                   | Γ φ IHφ ψ IHψ | Γ φ IHφ ψ IHψ  | Γ φ IHφ ψ IHψ
                   | Γ A φ IHφ | Γ A φ IHφ
                   | Γ A t₁ t₂
                   | Γ A t₁ t₂ ] ; intros Γ₁ s.
    - cbn.
      hypersimplify.
      apply idpath.
    - cbn.
      hypersimplify.
      apply idpath.
    - simpl ; cbn.
      rewrite IHφ, IHψ.
      hypersimplify.
      apply idpath.
    - simpl ; cbn.
      rewrite IHφ, IHψ.
      hypersimplify.
      apply idpath.
    - simpl ; cbn.
      rewrite IHφ, IHψ.
      hypersimplify.
      apply idpath.
    - simpl.
      hypersimplify.
      apply maponpaths.
      etrans.
      {
        exact (IHφ _ (⟨ s [π₁ (var (Γ₁ ×h A)) ]tm, π₂ (var (Γ₁ ×h A)) ⟩)%hol).
      }
      hypersimplify.
      revert s.
      use setquotunivprop'.
      {
        intro.
        apply isaset_hyperdoctrine_formula.
      }
      intro s.
      apply idpath.
    - simpl.
      hypersimplify.
      apply maponpaths.
      etrans.
      {
        exact (IHφ _ (⟨ s [π₁ (var (Γ₁ ×h A)) ]tm, π₂ (var (Γ₁ ×h A)) ⟩)%hol).
      }
      hypersimplify.
      revert s.
      use setquotunivprop'.
      {
        intro.
        apply isaset_hyperdoctrine_formula.
      }
      intro s.
      apply idpath.
    - simpl.
      hypersimplify.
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
      apply idpath.
    - simpl.
      hypersimplify.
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
      apply idpath.
  Qed.

  (** * 3. Interpretation of inductive natural numbers *)
  Proposition interpret_weak_tripos_is_inductive
    : interpret_form_weak_tripos H I (is_inductive_Form H)
      =
      is_inductive_nat N. 
  Proof.
    unfold is_inductive_nat, contains_zero, closed_suc.
    cbn.
    apply maponpaths.
    hypersimplify.
    apply idpath.
  Qed.

  (** * 4. Interpretation of subobjects *)
  Proposition interpret_weak_tripos_is_subobject_power_set_def_Form
              {A : TyF B}
              (φ : Form (TyF_to_Ty H A))
              (Hφ : interpret_form_weak_tripos H I φ
                    =
                    (tm_var (interpret_ty_tripos_to_topos H A) ~ tm_var _))
    : interpret_form_weak_tripos H I (is_subobject_power_set_def_Form H φ)
      =
      is_subobject_power_set_def_law (interpret_ty_tripos_to_topos H A).
  Proof.
    unfold is_subobject_power_set_def_law.
    simpl.
    do 2 apply maponpaths.
    etrans.
    {
      refine (_ @ maponpaths (λ z, z [ π₂ (tm_var _) ]) Hφ).
      rewrite interpret_weak_tripos_to_topos_subst_Form.
      apply idpath.
    }
    cbn.
    hypersimplify.
    apply idpath.
  Qed.

  Proposition interpret_weak_tripos_is_subobject_power_set_eq_Form
              {A : TyF B}
              (φ : Form (TyF_to_Ty H A))
              (Γ := interpret_ty_tripos_to_topos H A ×h interpret_ty_tripos_to_topos H A)
              (Hφ' : (interpret_form_weak_tripos H I (tripos_to_topos_eq H A)
                      ∧
                      (interpret_form_weak_tripos H I φ) [ π₁ (tm_var Γ) ])
                     =
                     (π₁ (tm_var Γ) ~ π₂ (tm_var Γ)))
    : interpret_form_weak_tripos H I (is_subobject_power_set_eq_Form H φ)
      =
      is_subobject_power_set_eq_law (interpret_ty_tripos_to_topos H A).
  Proof.
    unfold is_subobject_power_set_eq_law.
    simpl.
    do 2 apply maponpaths.
    etrans.
    {
      apply curry_eq.
    }
    apply maponpaths_2.
    pose (Ξ := ((ℙ (TyF_to_Ty H A) ×h TyF_to_Ty H A) ×h TyF_to_Ty H A)%hol).
    pose (Γ' := (ℙ%weak_tripos (interpret_ty_weak_tripos H I (TyF_to_Ty H A))
                 ×h interpret_ty_weak_tripos H I (TyF_to_Ty H A))
                 ×h interpret_ty_weak_tripos H I (TyF_to_Ty H A)).
    refine (_ @ maponpaths (λ z, z [ ⟨ π₂ (π₁ (tm_var Γ')) , π₂ (tm_var Γ') ⟩ ]) Hφ' @ _).
    - hypersimplify.
      refine (!_).
      etrans.
      {
        apply maponpaths.
        refine (!_).
        exact (interpret_weak_tripos_to_topos_subst_Form (π₂ (π₁ (var Ξ)))%hol φ).
      }
      etrans.
      {
        apply maponpaths_2.
        refine (!_).
        exact (interpret_weak_tripos_to_topos_subst_Form
                 ⟨ π₂ (π₁ (var Ξ)) , π₂ (var Ξ) ⟩%hol
                 _).
      }
      use hyperdoctrine_formula_eq.
      + use conj_intro.
        * use weaken_right.
          apply hyperdoctrine_hyp.
        * use weaken_left.
          apply hyperdoctrine_hyp.
      + use conj_intro.
        * use weaken_right.
          apply hyperdoctrine_hyp.
        * use weaken_left.
          apply hyperdoctrine_hyp.
    - unfold Γ, Γ'.
      hypersimplify.
      apply idpath.
  Qed.
  
  Proposition interpret_weak_tripos_is_subobject_power_set_Form
              {A : TyF B}
              (φ : Form (TyF_to_Ty H A))
              (Hφ : interpret_form_weak_tripos H I φ
                    =
                    (tm_var (interpret_ty_tripos_to_topos H A) ~ tm_var _))
              (Γ := interpret_ty_tripos_to_topos H A ×h interpret_ty_tripos_to_topos H A)
              (Hφ' : (interpret_form_weak_tripos H I (tripos_to_topos_eq H A)
                      ∧
                      (interpret_form_weak_tripos H I φ) [ π₁ (tm_var Γ) ])
                     =
                     (π₁ (tm_var Γ) ~ π₂ (tm_var Γ)))
    : interpret_form_weak_tripos H I (is_subobject_power_set_Form H φ)
      =
      is_subobject_power_set (interpret_ty_tripos_to_topos H A).
  Proof.
    unfold is_subobject_power_set_Form, is_subobject_power_set.
    refine (!_).
    etrans.
    {
      apply maponpaths_2.
      exact (!(interpret_weak_tripos_is_subobject_power_set_def_Form φ Hφ)).
    }
    etrans.
    {
      apply maponpaths.
      refine (!(interpret_weak_tripos_is_subobject_power_set_eq_Form φ _)).
      exact Hφ'.
    }
    apply idpath.
  Qed.

  Proposition interpret_weak_tripos_power_set_eq
              (A : TyF B)
    : interpret_form_weak_tripos H I (tripos_to_topos_power_set_eq H (TyF_to_Ty H A))
      =
      equal_subobject_power_set (interpret_ty_tripos_to_topos _ _).
  Proof.
    unfold equal_subobject_power_set.
    simpl.
    apply maponpaths.
    rewrite conj_sym.
    apply idpath.
  Qed.
  
  (** * 5. Interpretation of functions *)
  Proposition interpret_weak_tripos_dom_defined_function_Form
              {A₁ : TyF B}
              (A₂ : TyF B)
              (φ : Form (TyF_to_Ty H A₁))
              (Hφ : interpret_form_weak_tripos H I φ
                    =
                    (tm_var (interpret_ty_tripos_to_topos H A₁) ~ tm_var _))
    : interpret_form_weak_tripos H I (dom_defined_function_Form H A₂ φ)
      =
      exp_partial_setoid_dom_defined_law
        (interpret_ty_tripos_to_topos H A₁)
        (interpret_ty_tripos_to_topos H A₂).
  Proof.
    unfold exp_partial_setoid_dom_defined_law.
    simpl.
    do 2 apply maponpaths.
    etrans.
    {
      apply maponpaths.
      refine (_ @ maponpaths (λ z, z [ π₂ (π₁ (tm_var _)) ]) Hφ).
      rewrite interpret_weak_tripos_to_topos_subst_Form.
      apply idpath.
    }
    cbn.
    hypersimplify.
    apply idpath.
  Qed.

  Proposition interpret_weak_tripos_cod_defined_function_Form
              (A₁ : TyF B)
              {A₂ : TyF B}
              (ψ : Form (TyF_to_Ty H A₂))
              (Hψ : interpret_form_weak_tripos H I ψ
                    =
                    (tm_var (interpret_ty_tripos_to_topos H A₂) ~ tm_var _))
    : interpret_form_weak_tripos H I (cod_defined_function_Form H A₁ ψ)
      =
      exp_partial_setoid_cod_defined_law
        (interpret_ty_tripos_to_topos H A₁)
        (interpret_ty_tripos_to_topos H A₂).
  Proof.
    unfold exp_partial_setoid_cod_defined_law.
    simpl.
    do 2 apply maponpaths.
    etrans.
    {
      apply maponpaths.
      refine (_ @ maponpaths (λ z, z [ π₂ (tm_var _) ]) Hψ).
      rewrite interpret_weak_tripos_to_topos_subst_Form.
      apply idpath.
    }
    cbn.
    hypersimplify.
    apply idpath.
  Qed.

  Proposition interpret_weak_tripos_eq_defined_function_Form
              {A₁ A₂ : TyF B}
              {φ : Form (TyF_to_Ty H A₁)}
              {ψ : Form (TyF_to_Ty H A₂)}
              (Γ₁ := interpret_ty_tripos_to_topos H A₁ ×h interpret_ty_tripos_to_topos H A₁)
              (Hφ' : (interpret_form_weak_tripos H I (tripos_to_topos_eq H A₁)
                      ∧
                      (interpret_form_weak_tripos H I φ) [ π₁ (tm_var Γ₁) ])
                     =
                     (π₁ (tm_var Γ₁) ~ π₂ (tm_var _)))
              (Γ₂ := interpret_ty_tripos_to_topos H A₂ ×h interpret_ty_tripos_to_topos H A₂)
              (Hψ' : (interpret_form_weak_tripos H I (tripos_to_topos_eq H A₂)
                      ∧
                      (interpret_form_weak_tripos H I ψ) [ π₁ (tm_var Γ₂) ])
                     =
                     (π₁ (tm_var Γ₂) ~ π₂ (tm_var _)))
    : interpret_form_weak_tripos H I (eq_defined_function_Form H φ ψ)
      =
      exp_partial_setoid_eq_defined_law
        (interpret_ty_tripos_to_topos H A₁)
        (interpret_ty_tripos_to_topos H A₂).
  Proof.
    unfold exp_partial_setoid_eq_defined_law.
    simpl.
    do 4 apply maponpaths.
    refine (!_).
    etrans.
    {
      apply maponpaths_2.
      refine (_ @ maponpaths
                    (λ z, z [ ⟨ π₂ (π₁ (π₁ (π₁ (tm_var _)))) , π₂ (π₁ (π₁ (tm_var _))) ⟩ ])
                    (!Hφ')).
      hypersimplify.
      apply idpath.
    }
    unfold tripos_to_topos_tm_eq.
    rewrite !interpret_weak_tripos_to_topos_subst_Form.
    hypersimplify.
    rewrite conj_sym.
    rewrite <- curry_eq.
    do 2 apply maponpaths.
    etrans.
    {
      apply maponpaths_2.
      refine (_ @ maponpaths
                    (λ z, z [ ⟨ π₂ (π₁ (tm_var _)) , π₂ (tm_var _) ⟩ ])
                    (!Hψ')).
      hypersimplify.
      apply idpath.
    }
    hypersimplify.
    rewrite conj_sym.
    rewrite <- curry_eq.
    apply idpath.
  Qed.

  Proposition interpret_weak_tripos_unique_im_function_Form
              {A₁ A₂ : TyF B}
              (φ : Form (TyF_to_Ty H A₁))
              (ψ : Form (TyF_to_Ty H A₂))
              (Γ₂ := interpret_ty_tripos_to_topos H A₂ ×h interpret_ty_tripos_to_topos H A₂)
              (Hψ' : (interpret_form_weak_tripos H I (tripos_to_topos_eq H A₂)
                      ∧
                      (interpret_form_weak_tripos H I ψ) [ π₁ (tm_var Γ₂) ])
                     =
                     (π₁ (tm_var Γ₂) ~ π₂ (tm_var _)))
    : interpret_form_weak_tripos H I (unique_im_function_Form H A₁ ψ)
      =
      exp_partial_setoid_unique_im_law
        (interpret_ty_tripos_to_topos H A₁)
        (interpret_ty_tripos_to_topos H A₂).
  Proof.
    unfold exp_partial_setoid_unique_im_law.
    simpl.
    do 5 apply maponpaths.
    refine (!_).
    etrans.
    {
      refine (_ @ maponpaths
                    (λ z, z [ ⟨ π₂ (π₁ (tm_var _)) , π₂ (tm_var _) ⟩ ])
                    (!Hψ')).
      hypersimplify.
      apply idpath.
    }
    unfold tripos_to_topos_tm_eq.
    rewrite !interpret_weak_tripos_to_topos_subst_Form.
    hypersimplify.
    rewrite conj_sym.
    apply idpath.
  Qed.

  Proposition interpret_weak_tripos_im_exist_function_Form
              {A₁ A₂ : TyF B}
              (φ : Form (TyF_to_Ty H A₁))
              (ψ : Form (TyF_to_Ty H A₂))
              (Hφ : interpret_form_weak_tripos H I φ
                    =
                    (tm_var (interpret_ty_tripos_to_topos H A₁) ~ tm_var _))
    : interpret_form_weak_tripos H I (im_exist_function_Form H A₂ φ)
      =
      exp_partial_setoid_im_exists_law
        (interpret_ty_tripos_to_topos H A₁)
        (interpret_ty_tripos_to_topos H A₂).
  Proof.
    unfold exp_partial_setoid_im_exists_law.
    simpl.
    apply maponpaths.
    apply maponpaths_2.
    etrans.
    {
      refine (_ @ maponpaths (λ z, z [ π₂ (tm_var _) ]) Hφ).
      rewrite interpret_weak_tripos_to_topos_subst_Form.
      apply idpath.
    }
    cbn.
    hypersimplify.
    apply idpath.
  Qed.

  Proposition interpret_weak_tripos_is_function_Form
              {A₁ A₂ : TyF B}
              {φ : Form (TyF_to_Ty H A₁)}
              {ψ : Form (TyF_to_Ty H A₂)}
              (Hφ : interpret_form_weak_tripos H I φ
                    =
                    (tm_var (interpret_ty_tripos_to_topos H A₁) ~ tm_var _))
              (Hψ : interpret_form_weak_tripos H I ψ
                    =
                    (tm_var (interpret_ty_tripos_to_topos H A₂) ~ tm_var _))
              (Γ₁ := interpret_ty_tripos_to_topos H A₁ ×h interpret_ty_tripos_to_topos H A₁)
              (Hφ' : (interpret_form_weak_tripos H I (tripos_to_topos_eq H A₁)
                      ∧
                      (interpret_form_weak_tripos H I φ) [ π₁ (tm_var Γ₁) ])
                     =
                     (π₁ (tm_var Γ₁) ~ π₂ (tm_var _)))
              (Γ₂ := interpret_ty_tripos_to_topos H A₂ ×h interpret_ty_tripos_to_topos H A₂)
              (Hψ' : (interpret_form_weak_tripos H I (tripos_to_topos_eq H A₂)
                      ∧
                      (interpret_form_weak_tripos H I ψ) [ π₁ (tm_var Γ₂) ])
                     =
                     (π₁ (tm_var Γ₂) ~ π₂ (tm_var _)))
    : interpret_form_weak_tripos H I (is_function_Form H φ ψ)
      =
      @exp_partial_setoid_is_function
         _
         (interpret_ty_tripos_to_topos H A₁)
         (interpret_ty_tripos_to_topos H A₂).
  Proof.
    unfold exp_partial_setoid_is_function.
    refine (!_).
    etrans.
    {
      apply maponpaths_2.
      exact (!(interpret_weak_tripos_dom_defined_function_Form A₂ φ Hφ)).
    }
    etrans.
    {
      apply maponpaths.
      apply maponpaths_2.
      exact (!(interpret_weak_tripos_cod_defined_function_Form A₁ ψ Hψ)).
    }
    etrans.
    {
      do 2 apply maponpaths.
      apply maponpaths_2.
      exact (!(interpret_weak_tripos_eq_defined_function_Form Hφ' Hψ')).
    }
    etrans.
    {
      do 3 apply maponpaths.
      apply maponpaths_2.
      exact (!(interpret_weak_tripos_unique_im_function_Form φ ψ Hψ')).
    }
    etrans.
    {
      do 4 apply maponpaths.
      exact (!(interpret_weak_tripos_im_exist_function_Form φ ψ Hφ)).
    }
    apply idpath.
  Qed.

  Proposition interpret_weak_tripos_function_eq
              (A₁ A₂ : TyF B)
    : interpret_form_weak_tripos
        H I
        (tripos_to_topos_function_eq H (TyF_to_Ty H A₁) (TyF_to_Ty H A₂)%hol)
      =
      @exp_partial_setoid_eq
        _
        (interpret_ty_tripos_to_topos H A₁)
        (interpret_ty_tripos_to_topos H A₂).
  Proof.
    unfold exp_partial_setoid_eq.
    simpl.
    do 2 apply maponpaths.
    hypersimplify.
    apply idpath.
  Qed.

  (** * 6. Interpretation of definedness *)
  Proposition interpret_tripos_to_topos_def_eq
              (A : TyF B)
              (Γ := interpret_ty_tripos_to_topos H A ×h interpret_ty_tripos_to_topos H A)
    : (interpret_form_weak_tripos H I (tripos_to_topos_def H A)
       =
       (tm_var (interpret_ty_tripos_to_topos H A)
        ~
        tm_var (interpret_ty_tripos_to_topos H A)))
      ×
      ((interpret_form_weak_tripos H I (tripos_to_topos_eq H A)
        ∧
        (interpret_form_weak_tripos H I (tripos_to_topos_def H A)) [ π₁ (tm_var Γ) ])
       =
       (π₁ (tm_var Γ) ~ π₂ (tm_var Γ))).
  Proof.
    unfold Γ ; clear Γ.
    induction A as [ b | | | A IHA | A₁ IHA₁ A₂ IHA₂ | A₁ IHA₁ A₂ IHA₂ ].
    - (* Base b *)
      cbn.
      split.
      + use hyperdoctrine_formula_eq.
        * use eq_in_eq_partial_setoid.
          apply hyperdoctrine_refl.
        * apply truth_intro.
      + use hyperdoctrine_formula_eq.
        * use eq_in_eq_partial_setoid.
          use weaken_left.
          apply hyperdoctrine_hyp.
        * hypersimplify.
          use conj_intro ; [ | apply truth_intro ].
          use from_eq_in_eq_partial_setoid.
          apply hyperdoctrine_hyp.
    - (* 𝟙 *)
      cbn.
      split.
      + use hyperdoctrine_formula_eq.
        * use eq_in_eq_partial_setoid.
          apply hyperdoctrine_refl.
        * apply truth_intro.
      + use hyperdoctrine_formula_eq.
        * use eq_in_eq_partial_setoid.
          apply hyperdoctrine_unit_tm_eq.
        * hypersimplify.
          use conj_intro ; apply truth_intro.
    - (* ℕ *)
      split.
      + etrans.
        {
          apply interpret_weak_tripos_is_inductive.
        }
        simpl.
        use hyperdoctrine_formula_eq.
        * use eq_in_nat_partial_setoid.
          ** apply hyperdoctrine_refl.
          ** hypersimplify.
             apply hyperdoctrine_hyp.
        * refine (hyperdoctrine_cut _ _).
          {
            refine (eq_nat_partial_setoid_to_inductive _ _).
            apply hyperdoctrine_hyp.
          }
          hypersimplify.
          apply hyperdoctrine_hyp.
      + etrans.
        {
          apply maponpaths.
          apply maponpaths_2.
          apply interpret_weak_tripos_is_inductive.
        }
        simpl.
        use hyperdoctrine_formula_eq.
        * use eq_in_nat_partial_setoid.
          ** use weaken_left.
             apply hyperdoctrine_hyp.
          ** use weaken_right.
             apply hyperdoctrine_hyp.
        * use conj_intro.
          ** refine (hyperdoctrine_cut _ _).
             {
               refine (eq_nat_partial_setoid_to_eq _ _).
               apply hyperdoctrine_hyp.
             }
             hypersimplify.
             apply hyperdoctrine_hyp.
          ** refine (hyperdoctrine_cut _ _).
             {
               refine (eq_nat_partial_setoid_to_inductive _ _).
               apply hyperdoctrine_hyp.
             }
             hypersimplify.
             apply hyperdoctrine_hyp.
    - (* ℙ A *)
      induction IHA as [ IHA IHA' ].
      split.
      + etrans.
        {
          exact (interpret_weak_tripos_is_subobject_power_set_Form _ IHA IHA').
        }
        use hyperdoctrine_formula_eq.
        * use (eq_in_power_set_partial_setoid (interpret_ty_tripos_to_topos H A)).
          ** hypersimplify.
             apply hyperdoctrine_hyp.
          ** apply equal_subobject_power_set_refl.
        * refine (hyperdoctrine_cut _ _).
          {
            refine (eq_power_set_partial_setoid_subobject_l
                      (interpret_ty_tripos_to_topos H A)
                      _).
            apply hyperdoctrine_hyp.
          }
          hypersimplify.
          apply hyperdoctrine_hyp.
      + etrans.
        {
          apply maponpaths.
          apply maponpaths_2.
          exact (interpret_weak_tripos_is_subobject_power_set_Form _ IHA IHA').
        }
        etrans.
        {
          apply maponpaths_2.
          apply interpret_weak_tripos_power_set_eq.
        }
        unfold partial_setoid_formula.
        simpl.
        unfold power_set_per_form.
        rewrite <- hyperdoctrine_pair_eta.
        hypersimplify.
        rewrite conj_sym.
        apply idpath.
    - (* A₁ ×h A₂ *)
      induction IHA₁ as [ IHA₁ IHA₁' ].
      induction IHA₂ as [ IHA₂ IHA₂' ].
      split.
      + simpl.
        etrans.
        {
          apply maponpaths_2.
          refine (_ @ maponpaths (λ z, z [ π₁ (tm_var _) ]) IHA₁).
          rewrite interpret_weak_tripos_to_topos_subst_Form.
          apply idpath.
        }
        etrans.
        {
          apply maponpaths.
          refine (_ @ maponpaths (λ z, z [ π₂ (tm_var _) ]) IHA₂).
          rewrite interpret_weak_tripos_to_topos_subst_Form.
          apply idpath.
        }
        hypersimplify.
        use hyperdoctrine_formula_eq.
        * refine (eq_in_prod_partial_setoid
                    (interpret_ty_tripos_to_topos H A₁)
                    (interpret_ty_tripos_to_topos H A₂)
                    _
                    _).
          ** use weaken_left.
             apply hyperdoctrine_hyp.
          ** use weaken_right.
             apply hyperdoctrine_hyp.
        * use conj_intro.
          ** refine (eq_in_prod_partial_setoid_l
                       (interpret_ty_tripos_to_topos H A₁)
                       (interpret_ty_tripos_to_topos H A₂)
                       _).
             apply hyperdoctrine_hyp.
          ** refine (eq_in_prod_partial_setoid_r
                       (interpret_ty_tripos_to_topos H A₁)
                       (interpret_ty_tripos_to_topos H A₂)
                       _).
             apply hyperdoctrine_hyp.
      + simpl.
        hypersimplify.
        rewrite (eq_in_prod_partial_setoid_eq
                   (interpret_ty_tripos_to_topos H A₁)
                   (interpret_ty_tripos_to_topos H A₂)).
        refine (!_).
        etrans.
        {
          apply maponpaths_2.
          pose (interpret_ty_weak_tripos
                  H I
                  ((TyF_to_Ty H A₁ ×h TyF_to_Ty H A₂) ×h TyF_to_Ty H A₁ ×h TyF_to_Ty H A₂)%hol)
            as Γ.
          refine (_ @ maponpaths
                        (λ z, z [ ⟨ π₁ (π₁ (tm_var Γ)) , π₁ (π₂ (tm_var Γ)) ⟩ ])
                        (!IHA₁')).
          hypersimplify.
          apply idpath.
        }
        etrans.
        {
          apply maponpaths.
          pose (interpret_ty_weak_tripos
                  H I
                  ((TyF_to_Ty H A₁ ×h TyF_to_Ty H A₂) ×h TyF_to_Ty H A₁ ×h TyF_to_Ty H A₂)%hol)
            as Γ.
          refine (_ @ maponpaths
                        (λ z, z [ ⟨ π₂ (π₁ (tm_var Γ)) , π₂ (π₂ (tm_var Γ)) ⟩ ])
                        (!IHA₂')).
          hypersimplify.
          apply idpath.
        }
        hypersimplify.
        rewrite !interpret_weak_tripos_to_topos_subst_Form.
        hypersimplify.
        simpl.
        rewrite !conj_assoc.
        apply maponpaths.
        rewrite <- !conj_assoc.
        etrans.
        {
          apply maponpaths_2.
          apply conj_sym.
        }
        rewrite !conj_assoc.
        apply maponpaths.
        cbn.
        hypersimplify.
        apply idpath.
    - (* A₁ ⟶ A₂ *)
      induction IHA₁ as [ IHA₁ IHA₁' ].
      induction IHA₂ as [ IHA₂ IHA₂' ].
      split.
      + etrans.
        {
          exact (interpret_weak_tripos_is_function_Form IHA₁ IHA₂ IHA₁' IHA₂').
        }
        use hyperdoctrine_formula_eq.
        * use (eq_in_exp_partial_setoid
                 (interpret_ty_tripos_to_topos H A₁)
                 (interpret_ty_tripos_to_topos H A₂)).
          {
            hypersimplify.
            apply hyperdoctrine_hyp.
          }
          apply exp_partial_setoid_eq_refl.
        * refine (hyperdoctrine_cut _ _).
          {
            refine (from_eq_in_exp_partial_setoid_function_left
                      (interpret_ty_tripos_to_topos H A₁)
                      (interpret_ty_tripos_to_topos H A₂)
                      _).
            apply hyperdoctrine_hyp.
          }
          hypersimplify.
          apply hyperdoctrine_hyp.
      + etrans.
        {
          apply maponpaths.
          apply maponpaths_2.
          exact (interpret_weak_tripos_is_function_Form IHA₁ IHA₂ IHA₁' IHA₂').
        }
        etrans.
        {
          apply maponpaths_2.
          apply interpret_weak_tripos_function_eq.
        }
        unfold partial_setoid_formula.
        simpl.
        rewrite <- !hyperdoctrine_pair_eta.
        hypersimplify.
        rewrite conj_sym.
        apply idpath.
  Qed.

  Proposition interpret_tripos_to_topos_def
              (A : TyF B)
    : interpret_form_weak_tripos H I (tripos_to_topos_def H A)
      =
      (tm_var (interpret_ty_tripos_to_topos H A)
       ~
       tm_var (interpret_ty_tripos_to_topos H A)).
  Proof.
    exact (pr1 (interpret_tripos_to_topos_def_eq A)).
  Qed.

  Proposition interpret_tripos_to_topos_eq
              (A : TyF B)
              (Γ := interpret_ty_tripos_to_topos H A ×h interpret_ty_tripos_to_topos H A)
    : (interpret_form_weak_tripos H I (tripos_to_topos_eq H A)
       ∧
       (interpret_form_weak_tripos H I (tripos_to_topos_def H A)) [ π₁ (tm_var Γ) ])
      =
      (π₁ (tm_var Γ) ~ π₂ (tm_var Γ)).
  Proof.
    exact (pr2 (interpret_tripos_to_topos_def_eq A)).
  Qed.

  (** * 7. Interpretation of terms *)
  Proposition interpret_tm_tripos_to_topos_weak_tripos_tm
              {Γ A : TyF B}
              (t : TmF Γ A)
              (t' := interpret_tm_weak_tripos H I (TmF_to_Tm H t))
    : (tm_var (interpret_ty_tripos_to_topos _ Γ) ~ tm_var _)
      ⊢
      (interpret_tm_tripos_to_topos H t)
        [ ⟨ tm_var _
          ,
          t' ⟩ ].
  Proof.
    unfold t' ; clear t'.
    revert t.
    use setquotunivprop'.
    {
      intro.
      apply locally_propositional_preorder_hyperdoctrine.
    }
    intro t.
    induction t as [ Γ | A₁ A₂ A₃ t₁ IHt₁ t₂ IHt₂
                   | Γ
                   | Γ A₁ A₂ t₁ IHt₁ t₂ IHt₂ | Γ A₁ A₂ t IHt | Γ A₁ A₂ t IHt
                   | Γ | Γ t IHt ].
    - (* IdF *)
      cbn.
      hypersimplify.
      apply hyperdoctrine_hyp.
    - (* SubstF *)
      refine (hyperdoctrine_cut IHt₁ _).
      simpl.
      hypersimplify.
      use exists_intro.
      {
        exact (interpret_RawTm_weak_tripos _ _ (RawTmF_to_RawTm _ t₁)).
      }
      hypersimplify.
      use conj_intro.
      + apply hyperdoctrine_hyp.
      + refine (hyperdoctrine_cut _ _).
        {
          exact (partial_setoid_mor_cod_defined
                   (interpret_tm_tripos_to_topos H _)
                   _ _
                   (hyperdoctrine_hyp _)).
        }
        refine (hyperdoctrine_cut _ _).
        {
          refine (hyperdoctrine_cut
                    _
                    (hyperdoctrine_proof_subst
                       (interpret_tm_weak_tripos
                          H I
                          (TmF_to_Tm H (setquotpr (RawTmF_eqrel A₁ A₂) t₁)))
                       IHt₂)).
          hypersimplify.
          apply hyperdoctrine_hyp.
        }
        hypersimplify.
        apply hyperdoctrine_hyp.
    - (* TTF *)
      cbn.
      hypersimplify.
      apply hyperdoctrine_hyp.
    - (* PairF *)
      simpl.
      hypersimplify.
      use conj_intro.
      + refine (hyperdoctrine_cut IHt₁ _).
        hypersimplify.
        use hyperdoctrine_formula_eq_f.
        do 2 apply maponpaths.
        refine (!_).
        apply hyperdoctrine_pair_pr1.
      + refine (hyperdoctrine_cut IHt₂ _).
        hypersimplify.
        use hyperdoctrine_formula_eq_f.
        do 2 apply maponpaths.
        refine (!_).
        apply hyperdoctrine_pair_pr2.
    - (* Pr1F *)
      simpl.
      hypersimplify.
      use exists_intro.
      {
        exact (interpret_RawTm_weak_tripos _ _ (RawTmF_to_RawTm _ t)).
      }
      refine (hyperdoctrine_cut IHt _).
      hypersimplify.
      repeat use conj_intro.
      + apply hyperdoctrine_hyp.
      + refine (hyperdoctrine_cut _ _).
        {
          exact (partial_setoid_mor_cod_defined _ _ _ (hyperdoctrine_hyp _)).
        }
        refine (hyperdoctrine_cut _ _).
        {
          refine (eq_in_prod_partial_setoid_l
                    (interpret_ty_tripos_to_topos _ A₁)
                    (interpret_ty_tripos_to_topos _ A₂)
                    _).
          apply hyperdoctrine_hyp.
        }
        apply hyperdoctrine_hyp.
      + refine (hyperdoctrine_cut _ _).
        {
          exact (partial_setoid_mor_cod_defined _ _ _ (hyperdoctrine_hyp _)).
        }
        refine (hyperdoctrine_cut _ _).
        {
          refine (eq_in_prod_partial_setoid_r
                    (interpret_ty_tripos_to_topos _ A₁)
                    (interpret_ty_tripos_to_topos _ A₂)
                    _).
          apply hyperdoctrine_hyp.
        }
        apply hyperdoctrine_hyp.
    - (* Pr2F *)
      simpl.
      hypersimplify.
      use exists_intro.
      {
        exact (interpret_RawTm_weak_tripos _ _ (RawTmF_to_RawTm _ t)).
      }
      refine (hyperdoctrine_cut IHt _).
      hypersimplify.
      repeat use conj_intro.
      + apply hyperdoctrine_hyp.
      + refine (hyperdoctrine_cut _ _).
        {
          exact (partial_setoid_mor_cod_defined _ _ _ (hyperdoctrine_hyp _)).
        }
        refine (hyperdoctrine_cut _ _).
        {
          refine (eq_in_prod_partial_setoid_l
                    (interpret_ty_tripos_to_topos _ A₁)
                    (interpret_ty_tripos_to_topos _ A₂)
                    _).
          apply hyperdoctrine_hyp.
        }
        apply hyperdoctrine_hyp.
      + refine (hyperdoctrine_cut _ _).
        {
          exact (partial_setoid_mor_cod_defined _ _ _ (hyperdoctrine_hyp _)).
        }
        refine (hyperdoctrine_cut _ _).
        {
          refine (eq_in_prod_partial_setoid_r
                    (interpret_ty_tripos_to_topos _ A₁)
                    (interpret_ty_tripos_to_topos _ A₂)
                    _).
          apply hyperdoctrine_hyp.
        }
        apply hyperdoctrine_hyp.
    - (* ZeroF *)
      simpl.
      hypersimplify.
      use exists_intro.
      {
        exact !!.
      }
      unfold nat_per_Z_form.
      hypersimplify.
      cbn.
      rewrite subst_hd_nats_z.
      use conj_intro.
      + apply hyperdoctrine_hyp.
      + apply hyperdoctrine_refl.
    - (* SuccF *)
      simpl.
      hypersimplify.
      use exists_intro.
      {
        exact (interpret_RawTm_weak_tripos _ _ (RawTmF_to_RawTm _ t)).
      }
      refine (hyperdoctrine_cut IHt _).
      unfold nat_per_S_form.
      hypersimplify.
      rewrite subst_hd_nats_s.
      rewrite hyperdoctrine_pr1_subst.
      rewrite var_tm_subst.
      rewrite hyperdoctrine_pair_pr1.
      repeat use conj_intro.
      + apply hyperdoctrine_hyp.
      + refine (hyperdoctrine_cut _ _).
        {
          exact (partial_setoid_mor_cod_defined _ _ _ (hyperdoctrine_hyp _)).
        }
        apply hyperdoctrine_hyp.
      + apply hyperdoctrine_refl.
  Qed.

  (** * 8. Interpretation of provability *)
  Proposition interpret_prf_tripos_to_topos
              {Γ : TyF B}
              (φ : FormF Γ)
    : (interpret_form_weak_tripos H I (tripos_to_topos_def H Γ)
       ∧
       interpret_form_weak_tripos H I (tripos_to_topos_Form H φ))%hd
      =
      interpret_form_tripos_to_topos H φ.
  Proof.
    induction φ as [ Γ | Γ
                   | Γ φ IHφ ψ IHψ | Γ φ IHφ ψ IHψ  | Γ φ IHφ ψ IHψ
                   | Γ A φ IHφ | Γ A φ IHφ
                   | Γ A t₁ t₂
                   | Γ A t₁ t₂
                   | Γ A₁ A₂ f x y ].
    - simpl.
      rewrite !interpret_tripos_to_topos_def.
      rewrite conj_top.
      apply idpath.
    - simpl.
      rewrite conj_bot.
      apply idpath.
    - simpl.
      rewrite <- IHφ, <- IHψ.
      rewrite !conj_assoc.
      etrans.
      {
        apply maponpaths_2.
        refine (!_).
        apply conj_idem.
      }
      rewrite !conj_assoc.
      apply maponpaths.
      rewrite <- !conj_assoc.
      apply maponpaths_2.
      apply conj_sym.
    - simpl.
      rewrite <- IHφ, <- IHψ.
      rewrite conj_disj.
      apply idpath.
    - simpl.
      refine (_ @ conj_sym _ _).
      rewrite interpret_tripos_to_topos_def.
      rewrite <- IHφ, <- IHψ.
      rewrite <- !interpret_tripos_to_topos_def.
      use hyperdoctrine_formula_eq.
      + use conj_intro.
        {
          use weaken_left.
          apply hyperdoctrine_hyp.
        }
        use impl_intro.
        use hyp_ltrans.
        use conj_intro.
        {
          use weaken_left.
          apply hyperdoctrine_hyp.
        }
        use weaken_right.
        use hyp_sym.
        use hyp_ltrans.
        use weaken_right.
        refine (impl_elim _ _).
        * use weaken_left.
          apply hyperdoctrine_hyp.
        * use weaken_right.
          apply hyperdoctrine_hyp.
      + use conj_intro.
        {
          use weaken_left.
          apply hyperdoctrine_hyp.
        }
        use impl_intro.
        refine (hyperdoctrine_cut _ _).
        * refine (impl_elim _ (weaken_left (weaken_right (hyperdoctrine_hyp _) _) _)).
          use conj_intro.
          {
            do 2 use weaken_left.
            apply hyperdoctrine_hyp.
          }
          use weaken_right.
          apply hyperdoctrine_hyp.
        * use weaken_right.
          apply hyperdoctrine_hyp.          
    - refine (!_).
      etrans.
      {
        simpl.
        do 2 apply maponpaths.
        unfold per_subobject_forall_form_all.
        apply maponpaths.
        exact (!IHφ).
      }
      rewrite <- interpret_tripos_to_topos_def.
      etrans.
      {
        do 2 apply maponpaths.
        apply maponpaths_2.
        exact (!(interpret_tripos_to_topos_def (ProdF Γ A))).
      }
      simpl.
      use hyperdoctrine_formula_eq.
      + use conj_intro.
        {
          use weaken_left.
          apply hyperdoctrine_hyp.
        }
        use forall_intro.
        hypersimplify.
        use hyp_sym.
        refine (weaken_cut _ _).
        {
          use weaken_left.
          refine (forall_elim (hyperdoctrine_hyp _) _).
          exact (π₂ (tm_var _)).
        }
        use hyp_ltrans.
        use weaken_right.
        hypersimplify.
        rewrite <- hyperdoctrine_pair_eta.
        hypersimplify.
        use impl_intro.
        use hyp_sym.
        use hyp_rtrans.
        refine (hyperdoctrine_cut _ _).
        * refine (impl_elim _ (weaken_right (hyperdoctrine_hyp _) _)).
          use weaken_left.
          rewrite conj_sym.
          rewrite (interpret_weak_tripos_to_topos_subst_Form
                     (π₁ (var _))%hol
                     (tripos_to_topos_def H Γ)).
          apply hyperdoctrine_hyp.
        * use weaken_right.
          apply hyperdoctrine_hyp.
      + use conj_intro.
        {
          use weaken_left.
          apply hyperdoctrine_hyp.
        }
        use forall_intro.
        hypersimplify.
        use hyp_sym.
        refine (weaken_cut _ _).
        {
          use weaken_left.
          refine (forall_elim (hyperdoctrine_hyp _) _).
          exact (π₂ (tm_var _)).
        }
        use hyp_ltrans.
        use weaken_right.
        hypersimplify.
        rewrite <- !hyperdoctrine_pair_eta.
        rewrite !interpret_weak_tripos_to_topos_subst_Form.
        hypersimplify.
        use impl_intro.
        use hyp_sym.
        use hyp_rtrans.
        repeat use conj_intro.
        * do 3 use weaken_left.
          apply hyperdoctrine_hyp.
        * do 2 use weaken_left.
          use weaken_right.
          apply hyperdoctrine_hyp.
        * refine (impl_elim _ (weaken_right (hyperdoctrine_hyp _) _)).
          do 2 use weaken_left.
          use weaken_right.
          apply hyperdoctrine_hyp.
    - simpl.
      refine (!_).
      etrans.
      {
        apply maponpaths.
        exact (!IHφ).
      }
      simpl.
      use hyperdoctrine_formula_eq.
      + refine (exists_elim (hyperdoctrine_hyp _) _).
        use weaken_right.
        hypersimplify.
        use conj_intro.
        {
          do 2 use weaken_left.
          rewrite interpret_weak_tripos_to_topos_subst_Form.
          apply hyperdoctrine_hyp.
        }
        use exists_intro.
        {
          exact (π₂ (tm_var _)).
        }
        hypersimplify.
        rewrite <- hyperdoctrine_pair_eta.
        hypersimplify.
        use hyp_ltrans.
        use weaken_right.
        apply hyperdoctrine_hyp.
      + use hyp_sym.
        refine (exists_elim _ _).
        {
          use weaken_left.
          apply hyperdoctrine_hyp.
        }
        rewrite conj_subst.
        use hyp_ltrans.
        use weaken_right.
        hypersimplify.
        use exists_intro.
        {
          exact (π₂ (tm_var _)).
        }
        hypersimplify.
        rewrite <- hyperdoctrine_pair_eta.
        hypersimplify.
        repeat use conj_intro.
        * use weaken_left.
          rewrite interpret_weak_tripos_to_topos_subst_Form.
          apply hyperdoctrine_hyp.
        * use weaken_right.
          use weaken_left.
          apply hyperdoctrine_hyp.
        * do 2 use weaken_right.
          apply hyperdoctrine_hyp.
    - simpl.
      hypersimplify.
      pose (tm₁ := interpret_tm_weak_tripos H I (TmF_to_Tm H t₁)).
      pose (tm₂ := interpret_tm_weak_tripos H I (TmF_to_Tm H t₂)).
      use hyperdoctrine_formula_eq.
      + use exists_intro.
        {
          exact ⟨ tm₁ , tm₂ ⟩.
        }
        hypersimplify.
        rewrite interpret_tripos_to_topos_def.
        repeat use conj_intro.
        * use weaken_left.
          apply interpret_tm_tripos_to_topos_weak_tripos_tm.
        * use weaken_left.
          apply interpret_tm_tripos_to_topos_weak_tripos_tm.
        * refine (weaken_cut _ _).
          {
            use weaken_left.
            refine (hyperdoctrine_cut (interpret_tm_tripos_to_topos_weak_tripos_tm t₁) _).
            refine (partial_setoid_mor_cod_defined (interpret_tm_tripos_to_topos H t₁) _ _ _).
            apply hyperdoctrine_hyp.
          }
          use hyp_ltrans.
          use weaken_right.
          refine (hyperdoctrine_cut _ _).
          {
            use hyperdoctrine_formula_eq_f.
            refine (_ @ maponpaths
                          (λ z, z [ ⟨ tm₁ , tm₂ ⟩ ])
                          (interpret_tripos_to_topos_eq _)).
            hypersimplify.
            rewrite interpret_weak_tripos_to_topos_subst_Form.
            rewrite interpret_tripos_to_topos_def.
            hypersimplify.
            apply maponpaths_2.
            rewrite interpret_TmF_to_Tm_weak_tripos_pair.
            apply idpath.
          }
          hypersimplify.
          apply hyperdoctrine_hyp.
        * use weaken_left.
          refine (hyperdoctrine_cut (interpret_tm_tripos_to_topos_weak_tripos_tm t₁) _).
          refine (partial_setoid_mor_cod_defined (interpret_tm_tripos_to_topos H t₁) _ _ _).
          apply hyperdoctrine_hyp.
      + refine (exists_elim (hyperdoctrine_hyp _) _).
        use weaken_right.
        refine (weaken_cut _ _).
        {
          do 2 use weaken_left.
          refine (partial_setoid_mor_dom_defined (interpret_tm_tripos_to_topos H t₁) _ _ _).
          apply hyperdoctrine_hyp.
        }
        refine (weaken_cut _ _).
        {
          use weaken_right.
          refine (hyperdoctrine_cut
                    _
                    (hyperdoctrine_proof_subst
                       (π₁ (tm_var _))
                       (interpret_tm_tripos_to_topos_weak_tripos_tm t₁))).
          hypersimplify.
          apply hyperdoctrine_hyp.
        }
        refine (weaken_cut _ _).
        {
          use weaken_left.
          use weaken_right.
          refine (hyperdoctrine_cut
                    _
                    (hyperdoctrine_proof_subst
                       (π₁ (tm_var _))
                       (interpret_tm_tripos_to_topos_weak_tripos_tm t₂))).
          hypersimplify.
          apply hyperdoctrine_hyp.
        }
        hypersimplify.
        refine (weaken_cut _ _).
        {
          refine (partial_setoid_mor_unique_im (interpret_tm_tripos_to_topos H t₁) _ _).
          {
            do 5 use weaken_left.
            apply hyperdoctrine_hyp.
          }
          use weaken_left.
          use weaken_right.
          apply hyperdoctrine_hyp.
        }
        refine (weaken_cut _ _).
        {
          refine (partial_setoid_mor_unique_im (interpret_tm_tripos_to_topos H t₂) _ _).
          {
            do 5 use weaken_left.
            use weaken_right.
            apply hyperdoctrine_hyp.
          }
          use weaken_left.
          use weaken_right.
          apply hyperdoctrine_hyp.
        }
        rewrite interpret_tripos_to_topos_def.
        hypersimplify.
        use conj_intro.
        {
          do 4 use weaken_left.
          use weaken_right.
          apply hyperdoctrine_hyp.
        }
        use hyp_ltrans.
        refine (hyperdoctrine_cut _ _).
        {
          refine (partial_setoid_trans _ _ _).
          {
            use weaken_right.
            use weaken_left.
            use partial_setoid_sym.
            apply hyperdoctrine_hyp.
          }
          refine (partial_setoid_trans _ _ _).
          {
            do 4 use weaken_left.
            use weaken_right.
            use weaken_left.
            apply hyperdoctrine_hyp.
          }
          do 2 use weaken_right.
          apply hyperdoctrine_hyp.
        }
        rewrite interpret_weak_tripos_to_topos_subst_Form.
        rewrite interpret_TmF_to_Tm_weak_tripos_pair.
        refine (hyperdoctrine_cut _ _).
        {
          use hyperdoctrine_formula_eq_f.
          refine (_ @ maponpaths
                        (λ z, z [ ⟨ tm₁ , tm₂ ⟩ ] [ π₁ (tm_var _) ])
                        (!(interpret_tripos_to_topos_eq A))).
          hypersimplify.
          apply idpath.
        }
        hypersimplify.
        use weaken_left.
        apply hyperdoctrine_hyp.
    - simpl.
      unfold power_set_partial_setoid_in_form.
      hypersimplify.
      pose (tm₁ := interpret_tm_weak_tripos H I (TmF_to_Tm H t₁)).
      pose (tm₂ := interpret_tm_weak_tripos H I (TmF_to_Tm H t₂)).
      use hyperdoctrine_formula_eq.
      + use exists_intro.
        {
          exact ⟨ tm₁ , tm₂ ⟩.
        }
        hypersimplify.
        rewrite interpret_tripos_to_topos_def.
        repeat use conj_intro.
        * use weaken_left.
          apply interpret_tm_tripos_to_topos_weak_tripos_tm.
        * use weaken_left.
          apply interpret_tm_tripos_to_topos_weak_tripos_tm.
        * refine (hyperdoctrine_cut _ _).
          {
            use weaken_left.
            exact (interpret_tm_tripos_to_topos_weak_tripos_tm t₁).
          }
          refine (partial_setoid_mor_cod_defined (interpret_tm_tripos_to_topos H t₁) _ _ _).
          apply hyperdoctrine_hyp.
        * refine (hyperdoctrine_cut _ _).
          {
            use weaken_left.
            exact (interpret_tm_tripos_to_topos_weak_tripos_tm t₂).
          }
          refine (hyperdoctrine_cut _ _).
          {
            refine (partial_setoid_mor_cod_defined (interpret_tm_tripos_to_topos H t₂) _ _ _).
            apply hyperdoctrine_hyp.
          }
          unfold partial_setoid_formula.
          simpl.
          unfold power_set_per_form.
          hypersimplify.
          use weaken_left.
          apply hyperdoctrine_hyp.
        * use weaken_right.
          apply hyperdoctrine_hyp.
      + refine (exists_elim (hyperdoctrine_hyp _) _).
        use weaken_right.
        hypersimplify.
        rewrite interpret_tripos_to_topos_def.
        hypersimplify.
        refine (weaken_cut _ _).
        {
          do 2 use weaken_left.
          refine (partial_setoid_mor_dom_defined (interpret_tm_tripos_to_topos H t₁) _ _ _).
          apply hyperdoctrine_hyp.
        }
        refine (conj_intro _ _).
        {
          use weaken_right.
          apply hyperdoctrine_hyp.
        }
        refine (weaken_cut _ _).
        {
          use weaken_right.
          refine (hyperdoctrine_cut
                    _
                    (hyperdoctrine_proof_subst
                       (π₁ (tm_var _))
                       (interpret_tm_tripos_to_topos_weak_tripos_tm t₁))).
          hypersimplify.
          apply hyperdoctrine_hyp.
        }
        refine (weaken_cut _ _).
        {
          use weaken_left.
          use weaken_right.
          refine (hyperdoctrine_cut
                    _
                    (hyperdoctrine_proof_subst
                       (π₁ (tm_var _))
                       (interpret_tm_tripos_to_topos_weak_tripos_tm t₂))).
          hypersimplify.
          apply hyperdoctrine_hyp.
        }
        hypersimplify.
        refine (weaken_cut _ _).
        {
          refine (partial_setoid_mor_unique_im (interpret_tm_tripos_to_topos H t₁) _ _).
          {
            do 5 use weaken_left.
            apply hyperdoctrine_hyp.
          }
          use weaken_left.
          use weaken_right.
          apply hyperdoctrine_hyp.
        }
        refine (weaken_cut _ _).
        {
          refine (partial_setoid_mor_unique_im (interpret_tm_tripos_to_topos H t₂) _ _).
          {
            do 5 use weaken_left.
            use weaken_right.
            apply hyperdoctrine_hyp.
          }
          use weaken_left.
          use weaken_right.
          apply hyperdoctrine_hyp.
        }
        refine (is_subobject_power_set_eq (interpret_ty_tripos_to_topos H A) _ _ _).
        * use weaken_right.
          refine (eq_power_set_partial_setoid_subobject_r _ _).
          apply hyperdoctrine_hyp.
        * use weaken_left.
          use weaken_right.
          apply hyperdoctrine_hyp.
        * refine (equal_subobject_power_set_left (interpret_ty_tripos_to_topos H A) _ _).
          {
            use weaken_right.
            use eq_power_set_partial_setoid_subobject_equal.
            apply hyperdoctrine_hyp.
          }
          do 5 use weaken_left.
          do 3 use weaken_right.
          apply hyperdoctrine_hyp.
    - simpl.
      unfold function_maps_form.
      hypersimplify.
      pose (tmf := interpret_tm_weak_tripos H I (TmF_to_Tm H f)).
      pose (tmx := interpret_tm_weak_tripos H I (TmF_to_Tm H x)).
      pose (tmy := interpret_tm_weak_tripos H I (TmF_to_Tm H y)).
      rewrite interpret_tripos_to_topos_def.
      use hyperdoctrine_formula_eq.
      + use exists_intro.
        {
          exact ⟨ tmf , ⟨ tmx , tmy ⟩ ⟩.
        }
        hypersimplify.
        repeat use conj_intro.
        * use weaken_left.
          apply interpret_tm_tripos_to_topos_weak_tripos_tm.
        * use weaken_left.
          apply interpret_tm_tripos_to_topos_weak_tripos_tm.
        * use weaken_left.
          apply interpret_tm_tripos_to_topos_weak_tripos_tm.
        * refine (hyperdoctrine_cut _ _).
          {
            use weaken_left.
            exact (interpret_tm_tripos_to_topos_weak_tripos_tm f).
          }
          refine (partial_setoid_mor_cod_defined (interpret_tm_tripos_to_topos H f) _ _ _).
          apply hyperdoctrine_hyp.
        * use weaken_right.
          use hyperdoctrine_formula_eq_f.
          apply maponpaths.
          apply maponpaths_2.
          rewrite interpret_TmF_to_Tm_weak_tripos_pair.
          apply idpath.
      + refine (exists_elim (hyperdoctrine_hyp _) _).
        use weaken_right.
        hypersimplify.
        refine (weaken_cut _ _).
        {
          do 2 use weaken_left.
          refine (partial_setoid_mor_dom_defined (interpret_tm_tripos_to_topos H f) _ _ _).
          apply hyperdoctrine_hyp.
        }
        use conj_intro.
        {
          use weaken_right.
          apply hyperdoctrine_hyp.
        }
        refine (weaken_cut _ _).
        {
          use weaken_right.
          refine (hyperdoctrine_cut
                    _
                    (hyperdoctrine_proof_subst
                       (π₁ (tm_var _))
                       (interpret_tm_tripos_to_topos_weak_tripos_tm f))).
          hypersimplify.
          apply hyperdoctrine_hyp.
        }
        refine (weaken_cut _ _).
        {
          use weaken_left.
          use weaken_right.
          refine (hyperdoctrine_cut
                    _
                    (hyperdoctrine_proof_subst
                       (π₁ (tm_var _))
                       (interpret_tm_tripos_to_topos_weak_tripos_tm x))).
          hypersimplify.
          apply hyperdoctrine_hyp.
        }
        refine (weaken_cut _ _).
        {
          do 2 use weaken_left.
          use weaken_right.
          refine (hyperdoctrine_cut
                    _
                    (hyperdoctrine_proof_subst
                       (π₁ (tm_var _))
                       (interpret_tm_tripos_to_topos_weak_tripos_tm y))).
          hypersimplify.
          apply hyperdoctrine_hyp.
        }
        hypersimplify.
        refine (weaken_cut _ _).
        {
          refine (partial_setoid_mor_unique_im (interpret_tm_tripos_to_topos H f) _ _).
          {
            do 6 use weaken_left.
            apply hyperdoctrine_hyp.
          }
          do 2 use weaken_left.
          use weaken_right.
          apply hyperdoctrine_hyp.
        }
        refine (weaken_cut _ _).
        {
          refine (partial_setoid_mor_unique_im (interpret_tm_tripos_to_topos H x) _ _).
          {
            do 6 use weaken_left.
            use weaken_right.
            use weaken_left.
            apply hyperdoctrine_hyp.
          }
          do 2 use weaken_left.
          use weaken_right.
          apply hyperdoctrine_hyp.
        }
        refine (weaken_cut _ _).
        {
          refine (partial_setoid_mor_unique_im (interpret_tm_tripos_to_topos H y) _ _).
          {
            do 7 use weaken_left.
            do 2 use weaken_right.
            apply hyperdoctrine_hyp.
          }
          do 2 use weaken_left.
          use weaken_right.
          apply hyperdoctrine_hyp.
        }
        rewrite interpret_TmF_to_Tm_weak_tripos_pair.
        hypersimplify.
        refine (exp_partial_setoid_eq_defined
                  (interpret_ty_tripos_to_topos H A₁)
                  (interpret_ty_tripos_to_topos H A₂)
                  _ _ _ _).
        * do 2 use weaken_left.
          use weaken_right.
          refine (from_eq_in_exp_partial_setoid_function_left _ _ _).
          use partial_setoid_sym.
          apply hyperdoctrine_hyp.
        * use weaken_left.
          use weaken_right.
          apply hyperdoctrine_hyp.
        * use weaken_right.
          apply hyperdoctrine_hyp.
        * refine (from_exp_partial_setoid_eq _ _ _ _).
          {
            do 2 use weaken_left.
            use weaken_right.
            use from_eq_in_exp_partial_setoid_function_eq.
            apply hyperdoctrine_hyp.
          }
          do 7 use weaken_left.
          do 2 use weaken_right.
          apply hyperdoctrine_hyp.
  Qed.
  
  Proposition interpret_validity_tripos_to_topos
              {Γ : TyF B}
              {φ : FormF Γ}
              (p : interpret_form_weak_tripos H I (tripos_to_topos_def H Γ)
                   ⊢
                   interpret_form_weak_tripos H I (tripos_to_topos_Form H φ))
    : H ⊨ φ.
  Proof.
    use per_subobject_mor_law_over_id.
    cbn.
    rewrite <- interpret_tripos_to_topos_def.
    use (weaken_cut p).
    rewrite <- interpret_prf_tripos_to_topos.
    apply hyperdoctrine_hyp.
  Qed.

  Proposition tripos_to_topos_soundness
              {Γ : TyF B}
              {φ : FormF Γ}
              (p : H ⊨_{I} (tripos_to_topos_def H Γ ⇒ tripos_to_topos_Form H φ)%hol)
    : H ⊨ φ.
  Proof.
    use interpret_validity_tripos_to_topos.
    refine (hyperdoctrine_cut _ _).
    {
      refine (conj_intro (hyperdoctrine_hyp _) _).
      refine (hyperdoctrine_cut _ p).
      apply truth_intro.
    }
    simpl.
    refine (impl_elim _ (weaken_right (hyperdoctrine_hyp _) _)).
    use weaken_left.
    apply hyperdoctrine_hyp.
  Qed.

  Proposition tripos_to_topos_completeness
              {Γ : TyF B}
              {φ : FormF Γ}
              (p : H ⊨ φ)
    : H ⊨_{I} (tripos_to_topos_def H Γ ⇒ tripos_to_topos_Form H φ)%hol.
  Proof.
    apply from_per_subobject_mor_law_over_id in p.
    simpl in p.
    unfold weak_tripos_nats_validity ; simpl.
    use impl_intro.
    use weaken_right.
    rewrite interpret_tripos_to_topos_def.
    refine (hyperdoctrine_cut p _).
    rewrite <- interpret_prf_tripos_to_topos.
    use weaken_right.
    apply hyperdoctrine_hyp.
  Qed.
End TriposToToposHOL.
