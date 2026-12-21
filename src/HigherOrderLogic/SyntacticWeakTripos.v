(**

 The syntactic weak tripos

 We show how to construct a weak tripos using the syntax of higher-order logic that we
 described in the file `HOL.v`. This construction is essentially connecting syntactical
 constructs with their semantical counterparts. The most interesting aspect of this
 construction is the fact that we obtain a weak tripos that is valued in preorders,
 because we construct the type of formulas as an inductive type and the provability
 relation as an inductive family.

 In addition, our notion of term and provability are defined in such a way that we only
 get a tripos in a weak sense: comprehension does not necessarily exist as a term but we
 only have it via an axiom using an existential quantifier. This simplifies our syntax:
 if we would have comprehension as a term, then the types of terms and of formulas would
 be mutually dependent, whereas formulas depend on terms but not vice versa. 

 To obtain an actual weak tripos, we take the completion. We obtain the free topos via
 the tripos-to-topos construction.

 Content
 1. The category of types and terms
 2. The displayed category of formulas and proofs
 3. The syntactic preorder hyperdoctrine
 4. Fiberwise structure
 5. The syntax first-order preorder hyperdoctrine
 6. The natural numbers
 7. The syntactic weak tripos
 8. The syntactic topos

 *)
Require Import UniMath.MoreFoundations.All.
Require Import UniMath.CategoryTheory.Core.Prelude.
Require Import UniMath.CategoryTheory.Limits.Terminal.
Require Import UniMath.CategoryTheory.Limits.Initial.
Require Import UniMath.CategoryTheory.Limits.BinProducts.
Require Import UniMath.CategoryTheory.Limits.BinCoproducts.
Require Import UniMath.CategoryTheory.ElementaryTopos.
Require Import UniMath.CategoryTheory.Arithmetic.NNO.
Require Import UniMath.CategoryTheory.DisplayedCats.Core.
Require Import UniMath.CategoryTheory.DisplayedCats.Fibrations.
Require Import UniMath.CategoryTheory.DisplayedCats.Fiber.
Require Import UniMath.CategoryTheory.DisplayedCats.Fiberwise.FiberwiseTerminal.
Require Import UniMath.CategoryTheory.DisplayedCats.Fiberwise.FiberwiseInitial.
Require Import UniMath.CategoryTheory.DisplayedCats.Fiberwise.FiberwiseProducts.
Require Import UniMath.CategoryTheory.DisplayedCats.Fiberwise.FiberwiseCoproducts.
Require Import UniMath.CategoryTheory.DisplayedCats.Fiberwise.FiberwiseCartesianClosed.
Require Import UniMath.CategoryTheory.Hyperdoctrines.Hyperdoctrine.
Require Import UniMath.CategoryTheory.Hyperdoctrines.HyperdoctrineNat.
Require Import UniMath.CategoryTheory.Hyperdoctrines.FirstOrderHyperdoctrine.
Require Import UniMath.CategoryTheory.Hyperdoctrines.FirstOrderHyperdoctrineChosen.
Require Import UniMath.CategoryTheory.Hyperdoctrines.Tripos.
Require Import UniMath.CategoryTheory.Hyperdoctrines.TriposToTopos.
Require Import UniMath.CategoryTheory.Hyperdoctrines.Completion.Construction.
Require Import UniMath.CategoryTheory.Hyperdoctrines.Completion.Naturals.

Require Import HigherOrderLogic.HOL.

Local Open Scope hol.

Section SyntacticWeakTripos.
  Context (B : UU).

  (** * 1. The category of types and terms *)
  Definition syntactic_weak_tripos_precategory_data
    : precategory_data.
  Proof.
    use make_precategory_data.
    - use make_precategory_ob_mor.
      + exact (Ty B).
      + exact Tm.
    - exact (λ A, var _).
    - exact (λ (A₁ A₂ A₃ : Ty B) (t₁ : Tm A₁ A₂) (t₂ : Tm A₂ A₃), t₂ [ t₁ ]tm). 
  Defined.

  Proposition syntactic_weak_tripos_precategory_laws
    : is_precategory syntactic_weak_tripos_precategory_data.
  Proof.
    use make_is_precategory_one_assoc.
    - intros.
      apply SubstTm_Id.
    - intros.
      apply Id_SubstTm.
    - intros.
      refine (!_).
      apply CompSubstTm.
  Qed.
  
  Definition syntactic_weak_tripos_precategory
    : precategory.
  Proof.
    use make_precategory.
    - exact syntactic_weak_tripos_precategory_data.
    - exact syntactic_weak_tripos_precategory_laws.
  Defined.
  
  Definition syntactic_weak_tripos_category
    : category.
  Proof.
    use make_category.
    - exact syntactic_weak_tripos_precategory.
    - abstract
        (intros ? ? ;
         apply setproperty).
  Defined.

  Definition syntactic_weak_tripos_terminal
    : Terminal syntactic_weak_tripos_category.
  Proof.
    use make_Terminal.
    - exact 𝟙.
    - intros x.
      use make_iscontr.
      + exact !!.
      + abstract
          (intro f ;
           apply TTTmEq).
  Defined.

  Definition syntactic_weak_tripos_binproducts
    : BinProducts syntactic_weak_tripos_category.
  Proof.
    intros A₁ A₂.
    use make_BinProduct.
    - exact (A₁ ×h A₂).
    - exact (π₁ (var _)).
    - exact (π₂ (var _)).
    - intros Γ t₁ t₂.
      use make_iscontr.
      + refine (⟨ t₁ , t₂ ⟩ ,, _ ,, _).
        * abstract
            (cbn -[SubstTm Pr1Tm] ;
             rewrite Pr1Tm_Subst ;
             rewrite Id_SubstTm ;
             rewrite PairPr1Tm ;
             apply idpath).
        * abstract
            (cbn -[SubstTm Pr2Tm] ;
             rewrite Pr2Tm_Subst ;
             rewrite Id_SubstTm ;
             rewrite PairPr2Tm ;
             apply idpath).
      + abstract
          (intros ( s & p & q ) ;
           use subtypePath ;
           [ intro ; apply isapropdirprod ; apply homset_property| ] ;
           cbn ;
           cbn -[SubstTm Pr1Tm] in p ;
           rewrite Pr1Tm_Subst in p ;
           rewrite Id_SubstTm in p ;
           cbn -[SubstTm Pr2Tm] in q ;
           rewrite Pr2Tm_Subst in q ;
           rewrite Id_SubstTm in q ;
           rewrite (PairEtaTm s) ;
           rewrite p, q ;
           apply idpath).
  Defined.

  (** * 2. The displayed category of formulas and proofs *)
  Definition syntactic_weak_tripos_disp_cat_data
    : disp_cat_data syntactic_weak_tripos_category.
  Proof.
    simple refine ((_ ,, _) ,, _ ,, _).
    - exact Form.
    - exact (λ Γ₁ Γ₂ φ ψ t, ∥ φ ⊢ ψ [ t ] ∥).
    - abstract
        (cbn ;
         intros Γ φ ;
         apply hinhpr ;
         rewrite subst_Form_id ;
         apply Hyp).
    - abstract
        (cbn -[Tm ishinh] ;
         intros Γ₁ Γ₂ Γ₃ t₁ t₂ φ ψ χ p q ;
         revert p ;
         use factor_through_squash_hProp ;
         intro p ;
         revert q ;
         use factor_through_squash_hProp ;
         intro q ;
         use hinhpr ;
         refine (Cut p _) ;
         rewrite subst_Form_comp ;
         use SubstPrf ;
         exact q).
  Defined.

  Proposition locally_propositional_syntactic_weak_tripos_disp_cat
    : locally_propositional syntactic_weak_tripos_disp_cat_data.
  Proof.
    intro ; intros.
    apply propproperty.
  Qed.    
  
  Definition syntactic_weak_tripos_disp_cat
    : disp_cat syntactic_weak_tripos_category.
  Proof.
    simple refine (_ ,, _).
    - exact syntactic_weak_tripos_disp_cat_data.
    - abstract
        (repeat split ; intros ; try (apply isasetaprop) ; apply propproperty).
  Defined.

  Proposition syntactic_weak_tripos_disp_cat_over_id
              {Γ : syntactic_weak_tripos_category}
              {φ ψ : syntactic_weak_tripos_disp_cat Γ}
              (p : φ ⊢ ψ)
    : φ -->[ identity _ ] ψ.
  Proof.
    use hinhpr.
    cbn.
    rewrite subst_Form_id.
    exact p.
  Qed.
              
  Definition cleaving_syntactic_weak_tripos_disp_cat
    : cleaving syntactic_weak_tripos_disp_cat.
  Proof.
    intros Γ₁ Γ₂ s φ.
    simple refine (_ ,, _ ,, _).
    - exact (φ [ s ]).
    - abstract
        (apply hinhpr ;
         apply Hyp).
    - abstract
        (simpl ;
         intros Γ' s' Δ p ;
         use make_iscontr ;
         [
         | intro t ;
           use subtypePath ; [ intro ; apply homsets_disp | ] ;
           apply locally_propositional_syntactic_weak_tripos_disp_cat ] ;
         simple refine (_ ,, _) ;
         [ | apply locally_propositional_syntactic_weak_tripos_disp_cat ] ;
         revert p ;
         use factor_through_squash_hProp ;
         intro p ;
         apply hinhpr ;
         cbn in p ;
         rewrite <- subst_Form_comp ;
         exact p).
  Defined.

  (** * 3. The syntactic preorder hyperdoctrine *)
  Definition syntactic_weak_tripos_preorder_hyperdoctrine
    : preorder_hyperdoctrine.
  Proof.
    use make_preorder_hyperdoctrine.
    - exact syntactic_weak_tripos_category.
    - exact syntactic_weak_tripos_disp_cat.
    - exact syntactic_weak_tripos_terminal.
    - exact syntactic_weak_tripos_binproducts.
    - exact cleaving_syntactic_weak_tripos_disp_cat.
    - exact locally_propositional_syntactic_weak_tripos_disp_cat.
  Defined.

  Proposition syntactic_weak_tripos_pr1_var
              (Γ A : ty%hd syntactic_weak_tripos_preorder_hyperdoctrine)
    : (π₁ (tm_var (Γ ×h A)))%hd = π₁ (var _).
  Proof.
    use iscompsetquotpr.
    apply hinhpr.
    cbn.
    apply SubstId.
  Qed.

  Proposition syntactic_weak_tripos_subst
              {Γ Δ : ty%hd syntactic_weak_tripos_preorder_hyperdoctrine}
              (φ : form%hd Δ)
              (s : tm%hd Γ Δ)
    : (φ [ s ])%hd = φ [ s ].
  Proof.
    apply idpath.
  Qed.

  Proposition syntactic_weak_tripos_diag
              (A : ty%hd syntactic_weak_tripos_preorder_hyperdoctrine)
    : Δ_{A}%hd = ⟨ var _ , var _ ⟩.
  Proof.
    apply idpath.
  Qed.

  Proposition syntactic_weak_tripos_id
              (A : ty%hd syntactic_weak_tripos_preorder_hyperdoctrine)
    : identity A = var _.
  Proof.
    apply idpath.
  Qed.

  (** * 4. Fiberwise structure *)
  Definition syntactic_weak_tripos_fiberwise_terminal
    : fiberwise_terminal cleaving_syntactic_weak_tripos_disp_cat.
  Proof.
    use make_fiberwise_terminal_locally_propositional.
    - exact locally_propositional_syntactic_weak_tripos_disp_cat.
    - exact (λ _, ⊤).
    - abstract
        (intros Γ φ ;
         use hinhpr ; cbn ;
         apply TruthIntro).
    - abstract
        (intros Γ₁ Γ₂ ;
         use setquotunivprop ;
         intros t ;
         apply hinhpr ;
         apply Hyp).
  Defined.

  Definition syntactic_weak_tripos_fiberwise_initial
    : fiberwise_initial cleaving_syntactic_weak_tripos_disp_cat.
  Proof.
    use make_fiberwise_initial_locally_propositional.
    - exact locally_propositional_syntactic_weak_tripos_disp_cat.
    - exact (λ _, ⊥).
    - abstract
        (intros Γ φ ;
         use hinhpr ;
         apply FalseElim ;
         apply Hyp).
    - abstract
        (intros Γ₁ Γ₂ ;
         use setquotunivprop ;
         intros t ;
         apply hinhpr ;
         apply Hyp).
  Defined.

  Definition syntactic_weak_tripos_fiberwise_binproducts
    : fiberwise_binproducts cleaving_syntactic_weak_tripos_disp_cat.
  Proof.
    use make_fiberwise_binproducts_locally_propositional.
    - exact locally_propositional_syntactic_weak_tripos_disp_cat.
    - exact (λ _ φ ψ, φ ∧ ψ).
    - abstract
        (intros Γ φ ψ ;
         use syntactic_weak_tripos_disp_cat_over_id ;
         exact (ConjElimL (Hyp _))).
    - abstract
        (intros Γ φ ψ ;
         use syntactic_weak_tripos_disp_cat_over_id ;
         exact (ConjElimR (Hyp _))).
    - abstract
        (intros Γ φ ψ χ p ;
         use factor_through_squash_hProp ;
         intros q ;
         revert p ;
         use factor_through_squash_hProp ;
         intro p ;
         use hinhpr ;
         simpl ; cbn in * ;
         rewrite !subst_Form_id ;
         rewrite subst_Form_id in p ;
         rewrite subst_Form_id in q ;
         exact (ConjIntro p q)).
    - abstract
        (intros Γ₁ Γ₂ s φ ψ ;
         revert s ;
         use setquotunivprop ;
         intros t ;
         use syntactic_weak_tripos_disp_cat_over_id ;
         simpl ;
         apply Hyp).
  Defined.

  Definition syntactic_weak_tripos_fiberwise_bincoproducts
    : fiberwise_bincoproducts cleaving_syntactic_weak_tripos_disp_cat.
  Proof.
    use make_fiberwise_bincoproducts_locally_propositional.
    - exact locally_propositional_syntactic_weak_tripos_disp_cat.
    - exact (λ _ φ ψ, φ ∨ ψ).
    - abstract
        (intros Γ φ ψ ;
         use syntactic_weak_tripos_disp_cat_over_id ;
         exact (DisjIntroL (Hyp _))).
    - abstract
        (intros Γ φ ψ ;
         use syntactic_weak_tripos_disp_cat_over_id ;
         exact (DisjIntroR (Hyp _))).
    - abstract
        (intros Γ φ ψ χ p ;
         use factor_through_squash_hProp ;
         intros q ;
         revert p ;
         use factor_through_squash_hProp ;
         intro p ;
         use hinhpr ;
         simpl ; cbn in * ;
         rewrite !subst_Form_id ;
         rewrite subst_Form_id in p ;
         rewrite subst_Form_id in q ;
         exact (DisjElim
                  (Hyp _)
                  (Cut (ConjElimR (Hyp _)) p)
                  (Cut (ConjElimR (Hyp _)) q))).
    - abstract
        (intros Γ₁ Γ₂ s φ ψ ;
         revert s ;
         use setquotunivprop ;
         intros t ;
         use syntactic_weak_tripos_disp_cat_over_id ;
         simpl ;
         apply Hyp).
  Defined.

  Definition syntactic_weak_tripos_fiberwise_exponential
    : fiberwise_exponentials syntactic_weak_tripos_fiberwise_binproducts.
  Proof.
    use make_fiberwise_exponentials_locally_propositional.
    - exact locally_propositional_syntactic_weak_tripos_disp_cat.
    - exact (λ _ φ ψ, φ ⇒ ψ).
    - abstract
        (intros Γ φ ψ ;
         use syntactic_weak_tripos_disp_cat_over_id ;
         cbn ;
         exact (ImplElim (ConjElimL (Hyp _)) (ConjElimR (Hyp _)))).
    - abstract
        (intros Γ φ ψ χ ;
         use factor_through_squash_hProp ;
         intro p ;
         use syntactic_weak_tripos_disp_cat_over_id ;
         cbn in p ;
         rewrite subst_Form_id in p ;
         exact (ImplIntro
                  (Cut (ConjIntro (ConjElimR (Hyp _)) (ConjElimL (Hyp _))) p))).
    - abstract
        (intros Γ₁ Γ₂ s φ ψ ;
         revert s ;
         use setquotunivprop ;
         intros t ;
         use syntactic_weak_tripos_disp_cat_over_id ;
         simpl ;
         apply Hyp).
  Defined.

  Definition syntactic_weak_tripos_universal_quantifiers
    : universal_quantifiers syntactic_weak_tripos_preorder_hyperdoctrine.
  Proof.
    use universal_quantifiers_from_chosen.
    use make_universal_quantifiers_chosen.
    - exact (λ Γ A φ, ∀h φ).
    - abstract
        (intros Γ A φ ;
         use syntactic_weak_tripos_disp_cat_over_id ;
         simpl ;
         refine (Cut (ForallElim (π₂ (var _)) (Hyp (∀h (φ [ _ ])))) _) ;
         rewrite <- subst_Form_comp ;
         use eq_to_Prf ;
         refine (_ @ subst_Form_id _) ;
         apply maponpaths_2 ;
         refine (PairTm_Subst _ _ _ @ _) ;
         rewrite Pr2Tm_Subst ;
         rewrite <- CompSubstTm ;
         rewrite Pr1Tm_Subst ;
         rewrite !Id_SubstTm ;
         rewrite PairPr1Tm ;
         rewrite PairPr2Tm ;
         rewrite SubstTm_Id ;
         rewrite syntactic_weak_tripos_pr1_var ;
         rewrite <- PairEtaTm ;
         apply idpath).
    - abstract
        (intros Γ A ψ χ ;
         use factor_through_squash_hProp ;
         intro p ;
         use syntactic_weak_tripos_disp_cat_over_id ;
         rewrite syntactic_weak_tripos_pr1_var in p ;
         cbn in p ;
         rewrite subst_Form_id in p ;
         use ForallIntro ;
         exact p).
    - abstract
        (intros Γ₁ Γ₂ A s φ ;
         revert s ;
         use setquotunivprop ;
         intros t ;
         use syntactic_weak_tripos_disp_cat_over_id ;
         simpl ;
         use eq_to_Prf ;
         refine (maponpaths (λ z, ∀h (subst_Form z φ)) _) ;
         use iscompsetquotpr ;
         apply hinhpr ;
         cbn ;
         use PairEq ; [ apply ReflTermEq | ] ;
         apply IdSubst).
  Defined.

  Definition syntactic_weak_tripos_existential_quantifiers
    : existential_quantifiers syntactic_weak_tripos_preorder_hyperdoctrine.
  Proof.
    use existential_quantifiers_from_chosen.
    use make_existential_quantifiers_chosen.
    - exact (λ Γ A φ, ∃h φ).
    - abstract
        (intros Γ A φ ;
         use syntactic_weak_tripos_disp_cat_over_id ;
         simpl ;
         rewrite syntactic_weak_tripos_pr1_var ;
         use (ExistsIntro (π₂ (var _))) ;
         use eq_to_Prf ;
         refine (!_) ;
         refine (!(subst_Form_comp _ _ _) @ _ @ subst_Form_id _) ;
         refine (maponpaths (λ z, φ [ z ]) _) ;
         refine (PairTm_Subst _ _ _ @ _) ;
         rewrite Pr2Tm_Subst ;
         rewrite <- CompSubstTm ;
         rewrite !Pr1Tm_Subst ;
         rewrite !Id_SubstTm ;
         rewrite PairPr1Tm ;
         rewrite PairPr2Tm ;
         rewrite <- PairEtaTm ;
         apply idpath).
    - abstract
        (intros Γ A ψ χ ;
         use factor_through_squash_hProp ;
         intro p ;
         use syntactic_weak_tripos_disp_cat_over_id ;
         rewrite syntactic_weak_tripos_pr1_var in p ;
         refine (ExistsElim (Hyp _) (Cut (ConjElimR (Hyp _)) _)) ;
         refine (Cut p _) ;
         use eq_to_Prf ;
         apply subst_Form_id).
    - abstract
        (intros Γ₁ Γ₂ A s φ ;
         revert s ;
         use setquotunivprop ;
         intros t ;
         use syntactic_weak_tripos_disp_cat_over_id ;
         simpl ;
         use eq_to_Prf ;
         refine (maponpaths (λ z, ∃h (subst_Form z φ)) _) ;
         refine (!_) ;
         use iscompsetquotpr ;
         apply hinhpr ;
         cbn ;
         use PairEq ; [ apply ReflTermEq | ] ;
         apply IdSubst).
  Defined.

  Definition syntactic_weak_tripos_equality_formulas
    : equality_formulas syntactic_weak_tripos_preorder_hyperdoctrine.
  Proof.
    use make_equality_formulas.
    - exact (λ A φ, φ [ π₁ (var _) ] ∧ π₁ (var _) ≡ π₂ (var _)).
    - abstract
        (intros A φ ;
         use syntactic_weak_tripos_disp_cat_over_id ;
         simpl ;
         rewrite syntactic_weak_tripos_subst ;
         simpl ;
         rewrite <- subst_Form_comp ;
         rewrite Pr1Tm_Subst ;
         rewrite Pr2Tm_Subst ;
         rewrite Id_SubstTm ;
         rewrite syntactic_weak_tripos_diag ;
         rewrite PairPr1Tm ;
         rewrite PairPr2Tm ;
         rewrite subst_Form_id ;
         refine (ConjIntro (Hyp _) _) ;
         apply EqIntro).
    - abstract
        (intros A ψ χ ;
         use factor_through_squash_hProp ;
         intros p ;
         rewrite syntactic_weak_tripos_id in p ;
         rewrite subst_Form_id in p ;
         pose proof (SubstPrf (π₁ (var (A ×h A))) p) as q ;
         rewrite syntactic_weak_tripos_subst in q ;
         rewrite syntactic_weak_tripos_diag in q ;
         rewrite <- subst_Form_comp in q ;
         rewrite (PairTm_Subst _ (var A) (var A)) in q ;
         rewrite Id_SubstTm in q ;
         use syntactic_weak_tripos_disp_cat_over_id ;
         refine (Cut (EqElim
                        (φ := χ [ ⟨ π₁ (π₁ (var _)) , π₂ (var _) ⟩ ])
                        (ConjElimR (Hyp _)) _)
                   _) ;
         [ rewrite <- subst_Form_comp ;
           rewrite PairTm_Subst ;
           rewrite !Pr1Tm_Subst ;
           rewrite Pr2Tm_Subst ;
           rewrite Id_SubstTm ;
           rewrite PairPr1Tm ;
           rewrite PairPr2Tm ;
           refine (Cut (ConjElimL (Hyp _)) _) ;
           exact q
         | rewrite <- subst_Form_comp ;
           rewrite PairTm_Subst ;
           rewrite !Pr1Tm_Subst ;
           rewrite Pr2Tm_Subst ;
           rewrite Id_SubstTm ;
           rewrite PairPr1Tm ;
           rewrite PairPr2Tm ;
           rewrite <- PairEtaTm ;
           rewrite subst_Form_id ;
           apply Hyp ]).
  Defined.

  (** * 5. The syntax first-order preorder hyperdoctrine *)
  Definition syntactic_weak_tripos_first_order_preorder_hyperdoctrine
    : first_order_preorder_hyperdoctrine.
  Proof.
    use make_first_order_preorder_hyperdoctrine.
    - exact syntactic_weak_tripos_preorder_hyperdoctrine.
    - exact syntactic_weak_tripos_fiberwise_terminal.
    - exact syntactic_weak_tripos_fiberwise_initial.
    - exact syntactic_weak_tripos_fiberwise_binproducts.
    - exact syntactic_weak_tripos_fiberwise_bincoproducts.
    - exact syntactic_weak_tripos_fiberwise_exponential.
    - exact syntactic_weak_tripos_universal_quantifiers.
    - exact syntactic_weak_tripos_existential_quantifiers.
    - exact syntactic_weak_tripos_equality_formulas.
  Defined.

  (** * 6. The natural numbers *)
  Definition syntactic_weak_tripos_first_order_preorder_hyperdoctrine_nats_data
    : first_order_preorder_hyperdoctrine_nats_data
        syntactic_weak_tripos_first_order_preorder_hyperdoctrine.
  Proof.
    use make_first_order_preorder_hyperdoctrine_nats_data.
    - exact ℕ.
    - exact (ZeroTm _).
    - exact (SuccTm (var _)).
  Defined.

  Proposition syntactic_weak_tripos_first_order_preorder_hyperdoctrine_nats_axioms
    : first_order_preorder_hyperdoctrine_nats_axioms
        syntactic_weak_tripos_first_order_preorder_hyperdoctrine_nats_data.
  Proof.
    split.
    - use syntactic_weak_tripos_disp_cat_over_id.
      cbn -[SubstTm SuccTm Pr2Tm Pr1Tm].      
      use ForallIntro.
      use ImplIntro.
      refine (ImplElim _ (ZSNeq _ (π₂ (var _)))).
      refine (Cut (ConjElimR (Hyp _)) _).
      refine (Cut (ConjElimR (Hyp _)) _).
      rewrite Pr1Tm_Subst.
      rewrite !Pr2Tm_Subst.
      rewrite !Id_SubstTm.
      rewrite PairPr1Tm.
      rewrite PairPr2Tm.
      rewrite ZeroTm_Subst.
      rewrite SuccTm_Subst.
      rewrite Id_SubstTm.
      apply Hyp.
    - use syntactic_weak_tripos_disp_cat_over_id.
      cbn -[SubstTm SuccTm Pr2Tm Pr1Tm].      
      do 2 use ForallIntro.
      use ImplIntro.
      use ConjIntro.
      {
        apply TruthIntro.
      }
      refine (Cut (ConjElimR (Hyp _)) _).
      refine (Cut (ConjElimR (Hyp _)) _).
      rewrite !Pr1Tm_Subst.
      rewrite !Pr2Tm_Subst.
      rewrite !Id_SubstTm.
      rewrite !PairPr1Tm.
      rewrite !PairPr2Tm.
      rewrite !SuccTm_Subst.
      rewrite !Id_SubstTm.
      use SInj.
      apply Hyp.
  Qed.

  Definition syntactic_weak_tripos_first_order_preorder_hyperdoctrine_nats
    : first_order_preorder_hyperdoctrine_nats
        syntactic_weak_tripos_first_order_preorder_hyperdoctrine.
  Proof.
    use make_first_order_preorder_hyperdoctrine_nats.
    - exact syntactic_weak_tripos_first_order_preorder_hyperdoctrine_nats_data.
    - exact syntactic_weak_tripos_first_order_preorder_hyperdoctrine_nats_axioms.
  Defined.

  (** * 7. The syntactic weak tripos *)
  Definition syntactic_preorder_weak_tripos
    : weak_preorder_tripos.
  Proof.
    use make_weak_preorder_tripos.
    - exact syntactic_weak_tripos_first_order_preorder_hyperdoctrine.
    - intros A.
      simple refine (_ ,, _ ,, _).
      + exact (ℙ A).
      + exact (π₁ (var _) ∈ π₂ (var _)).
      + abstract
          (intros Γ R ;
           use syntactic_weak_tripos_disp_cat_over_id ;
           cbn -[SubstTm Pr2Tm Pr1Tm] ;
           refine (Cut (CA R) _) ;
           use eq_to_Prf ;
           refine (maponpaths (λ z, ∀h (∃h (∀h z))) _) ;
           unfold Tm_sub_pr_4_4, Tm_sub_pr_4_3, Tm_sub_pr_4_2 ;
           rewrite !Pr1Tm_Subst ;
           rewrite !Pr2Tm_Subst ;
           rewrite !Id_SubstTm ;
           rewrite PairPr1Tm ;
           rewrite PairPr2Tm ;
           apply idpath).
  Defined.

  Definition syntactic_weak_tripos
    : weak_tripos
    := weak_tripos_completion syntactic_preorder_weak_tripos.

  Definition syntactic_weak_tripos_with_nats
    : weak_tripos_with_nats.
  Proof.
    use make_weak_tripos_with_nats.
    - exact syntactic_weak_tripos.
    - use first_order_preorder_hyperdoctrine_completion_nats.
      exact syntactic_weak_tripos_first_order_preorder_hyperdoctrine_nats.
  Defined.
End SyntacticWeakTripos.

(** * 8. The syntactic topos *)
Definition syntactic_topos
  : Topos
  := weak_tripos_to_topos (syntactic_weak_tripos ∅).

Definition syntactic_topos_NNO
  : NNO (Topos_Terminal syntactic_topos)
  := weak_tripos_to_topos_NNO (syntactic_weak_tripos_with_nats ∅).

Definition syntactic_univalent_topos
  : univalent_Topos
  := weak_tripos_to_univalent_topos (syntactic_weak_tripos ∅).

Definition syntactic_univalent_topos_NNO
  : NNO (Topos_Terminal syntactic_univalent_topos)
  := weak_tripos_to_univalent_topos_NNO (syntactic_weak_tripos_with_nats ∅).
