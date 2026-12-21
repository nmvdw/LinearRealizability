(**

 Translation of the higher-order logic in the tripos-to-topos construction to the tripos

 Triposes give a categorical structure in which one can interpret higher-order logic. This
 version of higher-order logic supports basic type formers like the power set and the
 natural numbers. Toposes provide a richer version of higher-order logic where we can also
 have function types as a type former. The tripos-to-topos construct constructs a topos
 from every tripos, and the internal logic of that topos agrees with the tripos.

 We already have a concrete description of the internal logic of the tripos-to-topos
 construction, and here our goal is different. We give a syntacttic translation from
 higher-order Heyting arithmetic with functions to higher-order Heyting arithmetic. The
 purpose of this translation is as follows: to check whether a formula (that might use
 functions) holds in the tripos-to-topos construction, it suffices to check whether the
 translated formula holds in the tripos that we started with. This translation simplifies
 dealing with the internal logic of the tripos-to-topos construction.

 There are varous ideas behind this translation is as follows.
 - Triposes do not support function types, and hence we must translation function types in the
   tripos-to-topos construction to suitable types in the corresponding tripos. We use power set
   types for that, because the carrier of partial setoid of morphisms from `X` to `Y` is the
   power set `ℙ (X ×h Y)`. This is because morphisms are represents by functional relations.
 - In the tripos-to-topos construction, every element comes with an extent that describes its
   definedness. Using the notation of partial setoids, it is the formula `x ~ x` (noting that
   a partial setoid comes with a relation that only is required to be symmetric and transitive).
   We keep track of the extent of elements in the internal logic of the tripos-to-topos
   construction, so the translation needs to add definedness conditions at the appropriate
   places. This is, in fact, only needed for the universal quantifier, because we only want to
   quantify over defined elements.
 - For every type we also define a formula that represents equality of terms of that type.

 Content
 1. Syntactic translation of types
 2. Syntactic translation of terms
 3. Preliminary definitions for the syntactic translation of formulas
 3.1. Equality
 3.2. Inductive natural numbers
 3.3. Elements of the power set that are subobjects
 3.4. Elements of the power set that are functions
 3.5. Definedness for syntactic types
 4. The syntactic translation for formulas

 *)
Require Import UniMath.MoreFoundations.All.
Require Import UniMath.CategoryTheory.Core.Prelude.
Require Import UniMath.CategoryTheory.Hyperdoctrines.Hyperdoctrine.
Require Import UniMath.CategoryTheory.Hyperdoctrines.HyperdoctrineNat.
Require Import UniMath.CategoryTheory.Hyperdoctrines.FirstOrderHyperdoctrine.
Require Import UniMath.CategoryTheory.Hyperdoctrines.Tripos.

Require Import HigherOrderLogic.HOL.
Require Import HigherOrderLogic.HOLFunctions.

Local Open Scope hol.

Section TriposToToposTranslation.
  Context (B : UU).

  (** * 1. Syntactic translation of types *)
  Definition TyF_to_Ty
             (A : TyF B)
    : Ty B.
  Proof.
    induction A as [ b | | | A IHA | A₁ IHA₁ A₂ IHA₂ | A₁ IHA₁ A₂ IHA₂ ].
    - (* Base b *)
      exact (Base b).
    - (* 𝟙 *)
      exact 𝟙.
    - (* ℕ *)
      exact ℕ.
    - (* ℙ A *)
      exact (ℙ IHA).
    - (* A₁ ×h A₂ *)
      exact (IHA₁ ×h IHA₂).
    - (* A₁ ⟶ A₂ *)
      exact (ℙ (IHA₁ ×h IHA₂)).
  Defined.

  (** * 2. Syntactic translation of terms *)
  Definition RawTmF_to_RawTm
             {Γ A : TyF B}
             (t : RawTmF Γ A)
    : RawTm (TyF_to_Ty Γ) (TyF_to_Ty A).
  Proof.
    induction t as [ Γ | A₁ A₂ A₃ t₁ IHt₁ t₂ IHt₂
                   | Γ
                   | Γ A₁ A₂ t₁ IHt₁ t₂ IHt₂ | Γ A₁ A₂ t IHt | Γ A₁ A₂ t IHt
                   | Γ | Γ t IHt ].
    - (* IdF *)
      exact (Id _).
    - (* SubstF *)
      exact (Subst IHt₁ IHt₂).
    - (* TTF *)
      exact (TT _).
    - (* PairF *)
      exact (Pair IHt₁ IHt₂).
    - (* Pr1F *)
      exact (Pr1 IHt).
    - (* Pr2F *)
      exact (Pr2 IHt).
    - (* ZeroF *)
      exact Zero.
    - (* SuccF *)
      exact (Succ IHt).
  Defined.
  
  Proposition TermEqF_to_TermEq
              {Γ A : TyF B}
              {t₁ t₂ : RawTmF Γ A}
              (p : TermEqF t₁ t₂)
    : TermEq (RawTmF_to_RawTm t₁) (RawTmF_to_RawTm t₂).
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
      apply ReflTermEq.
    - (* SymTermEqF *)
      exact (SymTermEq IHp).
    - (* TransTermEqF *)
      exact (TransTermEq IHp IHq).
    - (* SubstEqF *)
      exact (SubstEq IHp IHq).
    - (* PairEqF *)
      exact (PairEq IHp IHq).
    - (* Pr1EqF *)
      exact (Pr1Eq IHp).
    - (* Pr2EqF *)
      exact (Pr2Eq IHp).
    - (* SuccEqF *)
      exact (SuccEq IHp).
    - (* IdSubstF *)
      exact (IdSubst _).
    - (* SubstIdF *)
      exact (SubstId _).
    - (* CompSubstF *)
      exact (CompSubst _ _ _).
    - (* TTSubstF *)
      apply TTSubst.
    - (* PairSubstF *)
      apply PairSubst.
    - (* Pr1SubstF *)
      apply Pr1Subst.
    - (* Pr2SubstF *)
      apply Pr2Subst.
    - (* ZSubstF *)
      apply ZSubst.
    - (* SSubstF *)
      apply SSubst.
    - (* PairPr1F *)
      apply PairPr1.
    - (* PairPr2F *)
      apply PairPr2.
    - (* TTEqF *)
      apply TTEq.
    - (* PairEtaF *)
      apply PairEta.
  Qed.
          
  Definition TmF_to_Tm
             {Γ A : TyF B}
             (t : TmF Γ A)
    : Tm (TyF_to_Ty Γ) (TyF_to_Ty A).
  Proof.
    revert t.
    use setquotuniv.
    - exact (λ t, setquotpr _ (RawTmF_to_RawTm t)).
    - abstract
        (intros t₁ t₂ ;
         use factor_through_squash ; [ apply setproperty | ]  ;
         intro p ;
         use iscompsetquotpr ;
         use hinhpr ;
         exact (TermEqF_to_TermEq p)).
  Defined.

  (** * 3. Preliminary definitions for the syntactic translation of formulas *)

  (** ** 3.1. Equality *)
  Definition tripos_to_topos_power_set_eq
             (A : Ty B)
    : Form (ℙ A ×h ℙ A)
    := let a := π₂ (var ((ℙ A ×h ℙ A) ×h A)) in
       let f₁ := π₂ (π₁ (var ((ℙ A ×h ℙ A) ×h A))) in
       let f₂ := π₁ (π₁ (var ((ℙ A ×h ℙ A) ×h A))) in
       (∀h (a ∈ f₁ ⇔ a ∈ f₂)).

  Definition tripos_to_topos_function_eq
             (A₁ A₂ : Ty B)
    : Form (ℙ (A₁ ×h A₂) ×h ℙ (A₁ ×h A₂))
    := let f := π₁ (π₁ (π₁ (var (((ℙ (_ ×h _) ×h ℙ (_ ×h _)) ×h _) ×h _)))) in
       let g := π₂ (π₁ (π₁ (var (((ℙ (_ ×h _) ×h ℙ (_ ×h _)) ×h _) ×h _)))) in
       let x := π₂ (π₁ (var (((ℙ (_ ×h _) ×h ℙ (_ ×h _)) ×h _) ×h _))) in
       let y := π₂ (var (((ℙ (_ ×h _) ×h ℙ (_ ×h _)) ×h _) ×h _)) in
       (∀h (∀h ((⟨ x , y ⟩ ∈ f) ⇔ (⟨ x , y ⟩ ∈ g)))).    

  Definition tripos_to_topos_eq
             (A : TyF B)
    : Form (TyF_to_Ty A ×h TyF_to_Ty A).
  Proof.
    induction A as [ b | | | A IHA | A₁ IHA₁ A₂ IHA₂ | A₁ IHA₁ A₂ IHA₂ ].
    - (* Base b *)
      exact (π₁ (var _) ≡ π₂ (var _)).
    - (* 𝟙 *)
      exact ⊤.
    - (* ℕ *)
      exact (π₁ (var _) ≡ π₂ (var _)).
    - (* ℙ A *)
      exact (tripos_to_topos_power_set_eq (TyF_to_Ty A)).
    - (* A₁ ×h A₂ *)
      exact (IHA₁ [ ⟨ π₁ (π₁ (var _)) , π₁ (π₂ (var _)) ⟩ ]
             ∧
             IHA₂ [ ⟨ π₂ (π₁ (var _)) , π₂ (π₂ (var _)) ⟩ ]).
    - (* A₁ ⟶ A₂ *)
      exact (tripos_to_topos_function_eq (TyF_to_Ty A₁) (TyF_to_Ty A₂)).
  Defined.

  Definition tripos_to_topos_tm_eq
             {Γ : Ty B}
             {A : TyF B}
             (t₁ t₂ : Tm Γ (TyF_to_Ty A))
    : Form Γ
    := (tripos_to_topos_eq A) [ ⟨ t₁ , t₂ ⟩ ].
             
  Notation "t₁ ~ t₂" := (tripos_to_topos_tm_eq t₁ t₂) : hol.
              
  (** ** 3.2. Inductive natural numbers *)
  Definition contains_zero_Form
    : @Form B (ℙ ℕ)
    := ZeroTm _ ∈ var _.

  Definition closed_suc_Form
    : @Form B (ℙ ℕ)
    := let p := π₁ (var (ℙ ℕ ×h ℕ)) in
       let n := π₂ (var (ℙ ℕ ×h ℕ)) in
       (∀h (n ∈ p ⇒ SuccTm n ∈ p)).

  Definition is_inductive_Form
    : @Form B ℕ
    := let n := π₁ (var (ℕ ×h ℙ ℕ)) in
       let p := π₂ (var (ℕ ×h ℙ ℕ)) in
       (∀h (contains_zero_Form [ p ] ⇒ closed_suc_Form [ p ] ⇒ n ∈ p)).

  (** ** 3.3. Elements of the power set that are subobjects *)
  Definition is_subobject_power_set_def_Form
             {A : TyF B}
             (φ : Form (TyF_to_Ty A))
    : Form (ℙ (TyF_to_Ty A))
    := let x := π₂ (var (ℙ _ ×h _)) in
       let f := π₁ (var (ℙ _ ×h _)) in
       (∀h (x ∈ f ⇒ φ [ x ])).

  Definition is_subobject_power_set_eq_Form
             {A : TyF B}
             (φ : Form (TyF_to_Ty A))
    : Form (ℙ (TyF_to_Ty A))
    := let y := π₂ (var ((ℙ _ ×h _) ×h _)) in
       let x := π₂ (π₁ (var ((ℙ _ ×h _) ×h _))) in
       let f := π₁ (π₁ (var ((ℙ _ ×h _) ×h _))) in
       (∀h (∀h (φ [ x ] ⇒ x ~ y ⇒ (x ∈ f) ⇒ (y ∈ f)))).

  Definition is_subobject_power_set_Form
             {A : TyF B}
             (φ : Form (TyF_to_Ty A))
    : Form (ℙ (TyF_to_Ty A))
    := is_subobject_power_set_def_Form φ
       ∧
       is_subobject_power_set_eq_Form φ.
           
  (** ** 3.4. Elements of the power set that are functions *)
  Definition dom_defined_function_Form
             {A₁ : TyF B}
             (A₂ : TyF B)
             (φ : Form (TyF_to_Ty A₁))
    : Form (ℙ (TyF_to_Ty A₁ ×h TyF_to_Ty A₂))
    := let f := π₁ (π₁ (var ((ℙ (_ ×h _) ×h _) ×h _))) in
       let x := π₂ (π₁ (var ((ℙ (_ ×h _) ×h _) ×h _))) in
       let y := π₂ (var ((ℙ (_ ×h _) ×h _) ×h _)) in
       (∀h (∀h (⟨ x , y ⟩ ∈ f ⇒ φ [ x ]))).

  Definition cod_defined_function_Form
             (A₁ : TyF B)
             {A₂ : TyF B}
             (ψ : Form (TyF_to_Ty A₂))
    : Form (ℙ (TyF_to_Ty A₁ ×h TyF_to_Ty A₂))
    := let f := π₁ (π₁ (var ((ℙ (_ ×h _) ×h _) ×h _))) in
       let x := π₂ (π₁ (var ((ℙ (_ ×h _) ×h _) ×h _))) in
       let y := π₂ (var ((ℙ (_ ×h _) ×h _) ×h _)) in
       (∀h (∀h (⟨ x , y ⟩ ∈ f ⇒ ψ [ y ]))).

  Definition eq_defined_function_Form
             {A₁ A₂ : TyF B}
             (φ : Form (TyF_to_Ty A₁))
             (ψ : Form (TyF_to_Ty A₂))
    : Form (ℙ (TyF_to_Ty A₁ ×h TyF_to_Ty A₂))
    := let f := π₁ (π₁ (π₁ (π₁ (var ((((ℙ (_ ×h _) ×h _) ×h _) ×h _) ×h _))))) in
       let x := π₂ (π₁ (π₁ (π₁ (var ((((ℙ (_ ×h _) ×h _) ×h _) ×h _) ×h _))))) in
       let x' := π₂ (π₁ (π₁ (var ((((ℙ (_ ×h _) ×h _) ×h _) ×h _) ×h _)))) in
       let y := π₂ (π₁ (var ((((ℙ (_ ×h _) ×h _) ×h _) ×h _) ×h _))) in
       let y' := π₂ (var ((((ℙ (_ ×h _) ×h _) ×h _) ×h _) ×h _)) in
       (∀h (∀h (∀h (∀h (φ [ x ] ⇒ x ~ x'
                        ⇒ ψ [ y ] ⇒ y ~ y'
                        ⇒ ⟨ x , y ⟩ ∈ f
                        ⇒ ⟨ x' , y' ⟩ ∈ f))))).

  Definition unique_im_function_Form
             (A₁ : TyF B)
             {A₂ : TyF B}
             (ψ : Form (TyF_to_Ty A₂))
    : Form (ℙ (TyF_to_Ty A₁ ×h TyF_to_Ty A₂))
    := let f := π₁ (π₁ (π₁ (var (((ℙ (_ ×h _) ×h _) ×h _) ×h _)))) in
       let x := π₂ (π₁ (π₁ (var (((ℙ (_ ×h _) ×h _) ×h _) ×h _)))) in
       let y := π₂ (π₁ (var (((ℙ (_ ×h _) ×h _) ×h _) ×h _))) in
       let y' := π₂ (var (((ℙ (_ ×h _) ×h _) ×h _) ×h _)) in
       (∀h (∀h (∀h (⟨ x , y ⟩ ∈ f ⇒ ⟨ x , y' ⟩ ∈ f ⇒ (ψ [ y ] ∧ y ~ y'))))).

  Definition im_exist_function_Form
             {A₁ : TyF B}
             (A₂ : TyF B)
             (φ : Form (TyF_to_Ty A₁))
    : Form (ℙ (TyF_to_Ty A₁ ×h TyF_to_Ty A₂))
    := let f := π₁ (var (ℙ (_ ×h _) ×h _)) in
       let x := π₂ (var (ℙ (_ ×h _) ×h _)) in
       let γ := π₁ (var ((ℙ (_ ×h _) ×h _) ×h _)) in
       (∀h (φ [ x ] ⇒ ∃h (⟨ x [ γ ]tm , π₂ (var _) ⟩ ∈ (f [ γ ]tm)))).

  Definition is_function_Form
             {A₁ A₂ : TyF B}
             (φ : Form (TyF_to_Ty A₁))
             (ψ : Form (TyF_to_Ty A₂))
    : Form (ℙ (TyF_to_Ty A₁ ×h TyF_to_Ty A₂))
    := dom_defined_function_Form A₂ φ
       ∧
       cod_defined_function_Form A₁ ψ
       ∧
       eq_defined_function_Form φ ψ
       ∧
       unique_im_function_Form A₁ ψ
       ∧
       im_exist_function_Form A₂ φ.

  (** ** 3.5. Definedness for syntactic types *)
  Definition tripos_to_topos_def
             (A : TyF B)
    : Form (TyF_to_Ty A).
  Proof.
    induction A as [ b | | | A IHA | A₁ IHA₁ A₂ IHA₂ | A₁ IHA₁ A₂ IHA₂ ].
    - (* Base b *)
      exact ⊤.
    - (* 𝟙 *)
      exact ⊤.
    - (* ℕ *)
      exact is_inductive_Form.
    - (* ℙ A *)
      exact (is_subobject_power_set_Form IHA).
    - (* A₁ ×h A₂ *)
      exact (IHA₁ [ π₁ (var _) ] ∧ IHA₂ [ π₂ (var _) ]).
    - (* A₁ ⟶ A₂ *)
      exact (is_function_Form IHA₁ IHA₂).
  Defined.

  (** * 4. The syntactic translation for formulas *)
  Definition tripos_to_topos_Form
             {Γ : TyF B}
             (φ : FormF Γ)
    : Form (TyF_to_Ty Γ).
  Proof.
    induction φ as [ Γ | Γ
                   | Γ φ IHφ ψ IHψ | Γ φ IHφ ψ IHψ  | Γ φ IHφ ψ IHψ
                   | Γ A φ IHφ | Γ A φ IHφ
                   | Γ A t₁ t₂
                   | Γ A t₁ t₂
                   | Γ A₁ A₂ f x y ].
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
      exact (∀h ((tripos_to_topos_def A) [ π₂ (var (TyF_to_Ty Γ ×h TyF_to_Ty A)) ] ⇒ IHφ)).
    - (* ∃h *)
      exact (∃h ((tripos_to_topos_def A) [ π₂ (var (TyF_to_Ty Γ ×h TyF_to_Ty A)) ] ∧ IHφ)).
    - (* ≡ *)
      exact ((tripos_to_topos_eq A) [ ⟨ TmF_to_Tm t₁ , TmF_to_Tm t₂ ⟩ ]).
    - (* ∈ *)
      exact (TmF_to_Tm t₁ ∈ TmF_to_Tm t₂).
    - (* FunEq *)
      exact (⟨ TmF_to_Tm x , TmF_to_Tm y ⟩ ∈ TmF_to_Tm f).
  Defined.

  Lemma TmF_to_Tm_var
        (Γ : TyF B)
    : TmF_to_Tm (var Γ)%holF = var _.
  Proof.
    apply idpath.
  Qed.

  Lemma TmF_to_Tm_subst
        {Γ Δ A : TyF B}
        (s : TmF Γ Δ)
        (t : TmF Δ A)
    : TmF_to_Tm (SubstTmF s t)%holF = (TmF_to_Tm t) [ TmF_to_Tm s ]tm.
  Proof.
    revert t.
    use setquotunivprop'.
    {
      intro.
      apply setproperty.
    }
    intro t.
    revert s.
    use setquotunivprop'.
    {
      intro.
      apply setproperty.
    }
    intro s.
    apply idpath.
  Qed.

  Lemma TmF_to_Tm_TT
        (Γ : TyF B)
    : TmF_to_Tm (TTTmF Γ) = TTTm _.
  Proof.
    apply idpath.
  Qed.

  Lemma TmF_to_Tm_pr1
        {Γ A₁ A₂ : TyF B}
        (t : TmF Γ (A₁ ×h A₂)%holF)
    : TmF_to_Tm (Pr1TmF t) = π₁ (TmF_to_Tm t).
  Proof.
    revert t.
    use setquotunivprop'.
    {
      intro.
      apply setproperty.
    }
    intro t.
    simpl.
    apply idpath.
  Qed.

  Lemma TmF_to_Tm_pr2
        {Γ A₁ A₂ : TyF B}
        (t : TmF Γ (A₁ ×h A₂)%holF)
    : TmF_to_Tm (Pr2TmF t) = π₂ (TmF_to_Tm t).
  Proof.
    revert t.
    use setquotunivprop'.
    {
      intro.
      apply setproperty.
    }
    intro t.
    simpl.
    apply idpath.
  Qed.

  Lemma TmF_to_Tm_pair
        {Γ A₁ A₂ : TyF B}
        (t₁ : TmF Γ A₁)
        (t₂ : TmF Γ A₂)
    : TmF_to_Tm (PairTmF t₁ t₂) = ⟨ TmF_to_Tm t₁ , TmF_to_Tm t₂ ⟩.
  Proof.
    revert t₁.
    use setquotunivprop'.
    {
      intro.
      apply setproperty.
    }
    intro t₁.
    revert t₂.
    use setquotunivprop'.
    {
      intro.
      apply setproperty.
    }
    intro t₂.
    simpl.
    apply idpath.
  Qed.

  Lemma TmF_to_Tm_Zero
        (Γ : TyF B)
    : TmF_to_Tm (ZeroTmF Γ) = ZeroTm _.
  Proof.
    apply idpath.
  Qed.

  Lemma TmF_to_Tm_Succ
        {Γ : TyF B}
        (t : TmF Γ ℕ%holF)
    : TmF_to_Tm (SuccTmF t) = SuccTm (TmF_to_Tm t).
  Proof.
    revert t.
    use setquotunivprop'.
    {
      intro.
      apply setproperty.
    }
    intro t.
    simpl.
    apply idpath.
  Qed.

  Proposition tripos_to_topos_Form_subst
              {Γ Δ : TyF B}
              (φ : FormF Δ)
              (s : TmF Γ Δ)
    : tripos_to_topos_Form (φ [ s ])%holF
      =
      (tripos_to_topos_Form φ) [ TmF_to_Tm s ].
  Proof.
    revert Γ s.
    induction φ as [ Δ | Δ
                   | Δ φ IHφ ψ IHψ | Δ φ IHφ ψ IHψ  | Δ φ IHφ ψ IHψ
                   | Δ A φ IHφ | Δ A φ IHφ
                   | Δ A t₁ t₂
                   | Δ A t₁ t₂
                   | Δ A₁ A₂ f x y ] ; intros Γ s.
    - cbn.
      apply idpath.
    - cbn.
      apply idpath.
    - simpl.
      rewrite IHφ, IHψ.
      apply idpath.
    - simpl.
      rewrite IHφ, IHψ.
      apply idpath.
    - simpl.
      rewrite IHφ, IHψ.
      apply idpath.
    - simpl.
      rewrite IHφ.
      apply maponpaths.
      rewrite <- subst_Form_comp.
      rewrite Pr2Tm_Subst.
      rewrite Id_SubstTm.
      rewrite PairPr2Tm.
      rewrite TmF_to_Tm_pair.
      rewrite TmF_to_Tm_pr2.
      rewrite TmF_to_Tm_var.
      rewrite TmF_to_Tm_subst.
      rewrite TmF_to_Tm_pr1.
      rewrite TmF_to_Tm_var.
      apply idpath.
    - simpl.
      rewrite IHφ.
      apply maponpaths.
      rewrite <- subst_Form_comp.
      rewrite Pr2Tm_Subst.
      rewrite Id_SubstTm.
      rewrite PairPr2Tm.
      rewrite TmF_to_Tm_pair.
      rewrite TmF_to_Tm_pr2.
      rewrite TmF_to_Tm_var.
      rewrite TmF_to_Tm_subst.
      rewrite TmF_to_Tm_pr1.
      rewrite TmF_to_Tm_var.
      apply idpath.
    - simpl.
      rewrite <- subst_Form_comp.
      rewrite !TmF_to_Tm_subst.
      rewrite PairTm_Subst.
      apply idpath.
    - simpl.
      rewrite !TmF_to_Tm_subst.
      apply idpath.
    - simpl.
      rewrite !TmF_to_Tm_subst.
      rewrite PairTm_Subst.
      apply idpath.
  Qed.
End TriposToToposTranslation.
