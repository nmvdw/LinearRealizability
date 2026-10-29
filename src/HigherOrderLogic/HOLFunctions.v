(**

 Higher-order logic with functions

 Topos are a natural place to interpret higher-order logic, and in particular, higher-order
 Heyting arithmetic. However, higher-order Heyting arithmetic usually only comes with power
 sets, whereas toposes also allows one to take exponentials. In this file, we define a
 version of higher-order logic with function types. There are two peculiar features to the
 way we define this logic:
 - Rather than having application as a term former, we have a formula that represents the
   equation `f x = y`. Such a formula allows us to talk about applications without
   introducing the term former.
 - Lambda abstraction only is assumed as an axiom in the derivability relation
 The reason behind these choices lies in the fact that our main application is the
 tripos-to-topos construction and the fact that we want to translate formulas in this topos
 to the tripos that one starts with. Every term must be translated to a morphism in the
 tripos, but lambda abstraction and evaluation are given by formulas in the tripos. Hence,
 we cannot translate these terms in the topos to terms in the tripos. For this reason, we
 represent these terms either via a formula (application) or we use an axiom.

 Content
 1. Syntactic types
 2. Terms
 3. Quotiented terms
 4. Formulas

 *)
Require Import UniMath.MoreFoundations.All.
Require Import UniMath.CategoryTheory.Core.Prelude.
Require Import UniMath.CategoryTheory.DisplayedCats.Core.
Require Import UniMath.CategoryTheory.Hyperdoctrines.Hyperdoctrine.
Require Import UniMath.CategoryTheory.Hyperdoctrines.HyperdoctrineNat.
Require Import UniMath.CategoryTheory.Hyperdoctrines.FirstOrderHyperdoctrine.
Require Import UniMath.CategoryTheory.Hyperdoctrines.Tripos.

Declare Scope holF.
Delimit Scope holF with holF.

Local Open Scope holF.

(** * 1. Syntactic types *)
Inductive TyF (B : UU) : UU :=
| BaseF : B → TyF B
| UnitF : TyF B
| NatF : TyF B
| PowF : TyF B → TyF B
| ProdF : TyF B → TyF B → TyF B
| FunF : TyF B → TyF B → TyF B.

Arguments BaseF {B} _.
Arguments UnitF {B}.
Arguments NatF {B}.
Arguments PowF {B} _.
Arguments ProdF {B} _ _.
Arguments FunF {B} _ _.

Notation "'ℕ'" := NatF : holF.
Notation "'𝟙'" := UnitF : holF.
Notation "'ℙ'" := PowF : holF.
Notation "A ×h B" := (ProdF A B) : holF.
Notation "A ⟶ B" := (FunF A B) : holF.

(** * 2. Terms *)
Inductive RawTmF {B : UU} : TyF B → TyF B → UU :=
| IdF : ∏ (A : TyF B), RawTmF A A
| SubstF : ∏ {A₁ A₂ A₃ : TyF B}, RawTmF A₁ A₂ → RawTmF A₂ A₃ → RawTmF A₁ A₃
| TTF : ∏ (Γ : TyF B), RawTmF Γ 𝟙
| PairF : ∏ {Γ A₁ A₂ : TyF B}, RawTmF Γ A₁ → RawTmF Γ A₂ → RawTmF Γ (A₁ ×h A₂)
| Pr1F : ∏ {Γ A₁ A₂ : TyF B}, RawTmF Γ (A₁ ×h A₂) → RawTmF Γ A₁
| Pr2F : ∏ {Γ A₁ A₂ : TyF B}, RawTmF Γ (A₁ ×h A₂) → RawTmF Γ A₂
| ZeroF : ∏ {Γ : TyF B}, RawTmF Γ ℕ
| SuccF : ∏ {Γ : TyF B}, RawTmF Γ ℕ → RawTmF Γ ℕ.
                                                                                             
Inductive TermEqF {B : UU} : ∏ {Γ A : TyF B}, RawTmF Γ A → RawTmF Γ A → UU :=
(** Structural equalities *)
| ReflTermEqF : ∏ {Γ A : TyF B}
                  (t : RawTmF Γ A),
    TermEqF t t
| SymTermEqF : ∏ {Γ A : TyF B}
                 {t₁ t₂ : RawTmF Γ A}
                 (p : TermEqF t₁ t₂),
    TermEqF t₂ t₁
| TransTermEqF : ∏ {Γ A : TyF B}
                   {t₁ t₂ t₃ : RawTmF Γ A}
                   (p : TermEqF t₁ t₂)
                   (q : TermEqF t₂ t₃),
    TermEqF t₁ t₃
(** Congruence equations *)
| SubstEqF : ∏ {A₁ A₂ A₃ : TyF B}
               {s₁ s₂ : RawTmF A₁ A₂}
               {t₁ t₂ : RawTmF A₂ A₃}
               (p : TermEqF s₁ s₂)
               (q : TermEqF t₁ t₂),
    TermEqF (SubstF s₁ t₁) (SubstF s₂ t₂)
| PairEqF : ∏ {Γ A₁ A₂ : TyF B}
              {t₁ t₁' : RawTmF Γ A₁}
              {t₂ t₂' : RawTmF Γ A₂}
              (p : TermEqF t₁ t₁')
              (q : TermEqF t₂ t₂'),
    TermEqF (PairF t₁ t₂) (PairF t₁' t₂')
| Pr1EqF : ∏ {Γ A₁ A₂ : TyF B}
             {t₁ t₁' : RawTmF Γ (A₁ ×h A₂)}
             (p : TermEqF t₁ t₁'),
    TermEqF (Pr1F t₁) (Pr1F t₁')
| Pr2EqF : ∏ {Γ A₁ A₂ : TyF B}
             {t₁ t₁' : RawTmF Γ (A₁ ×h A₂)}
             (p : TermEqF t₁ t₁'),
    TermEqF (Pr2F t₁) (Pr2F t₁')
| SuccEqF : ∏ {Γ : TyF B}
              {t₁ t₁' : RawTmF Γ ℕ}
              (p : TermEqF t₁ t₁'),
    TermEqF (SuccF t₁) (SuccF t₁')
(** Structural equations *)
| IdSubstF : ∏ {Γ₁ Γ₂ : TyF B}
               (s : RawTmF Γ₁ Γ₂),
    TermEqF (SubstF s (IdF _)) s
| SubstIdF : ∏ {Γ₁ Γ₂ : TyF B}
               (s : RawTmF Γ₁ Γ₂),
    TermEqF (SubstF (IdF _) s) s
| CompSubstF : ∏ {Γ₁ Γ₂ Γ₃ A : TyF B}
                 (s₁ : RawTmF Γ₁ Γ₂)
                 (s₂ : RawTmF Γ₂ Γ₃)
                 (t : RawTmF Γ₃ A),
    TermEqF (SubstF (SubstF s₁ s₂) t) (SubstF s₁ (SubstF s₂ t))
(** Substitution equations *)
| TTSubstF : ∏ {Γ₁ Γ₂ : TyF B}
               (s : RawTmF Γ₁ Γ₂),
    TermEqF (SubstF s (TTF _)) (TTF _)
| PairSubstF : ∏ {Γ₁ Γ₂ A₁ A₂ : TyF B}
                 (s : RawTmF Γ₁ Γ₂)
                 (t₁ : RawTmF Γ₂ A₁)
                 (t₂ : RawTmF Γ₂ A₂),
    TermEqF (SubstF s (PairF t₁ t₂)) (PairF (SubstF s t₁) (SubstF s t₂))
| Pr1SubstF : ∏ {Γ₁ Γ₂ A₁ A₂ : TyF B}
                (s : RawTmF Γ₁ Γ₂)
                (t : RawTmF Γ₂ (A₁ ×h A₂)),
    TermEqF (SubstF s (Pr1F t)) (Pr1F (SubstF s t))
| Pr2SubstF : ∏ {Γ₁ Γ₂ A₁ A₂ : TyF B}
                (s : RawTmF Γ₁ Γ₂)
                (t : RawTmF Γ₂ (A₁ ×h A₂)),
    TermEqF (SubstF s (Pr2F t)) (Pr2F (SubstF s t))
| ZSubstF : ∏ {Γ₁ Γ₂ : TyF B}
              (s : RawTmF Γ₁ Γ₂),
    TermEqF (SubstF s ZeroF) ZeroF
| SSubstF : ∏ {Γ₁ Γ₂ : TyF B}
              (s : RawTmF Γ₁ Γ₂)
              (n : RawTmF Γ₂ ℕ),
    TermEqF (SubstF s (SuccF n)) (SuccF (SubstF s n))
(** β-equalities *)
| PairPr1F : ∏ {Γ A₁ A₂ : TyF B}
               (t₁ : RawTmF Γ A₁)
               (t₂ : RawTmF Γ A₂),
    TermEqF (Pr1F (PairF t₁ t₂)) t₁
| PairPr2F : ∏ {Γ A₁ A₂ : TyF B}
               (t₁ : RawTmF Γ A₁)
               (t₂ : RawTmF Γ A₂),
    TermEqF (Pr2F (PairF t₁ t₂)) t₂
(** η-equalities *)
| TTEqF : ∏ {Γ : TyF B}
            (t : RawTmF Γ 𝟙),
    TermEqF t (TTF _)
| PairEtaF : ∏ {Γ A₁ A₂ : TyF B}
               (t : RawTmF Γ (A₁ ×h A₂)),
    TermEqF t (PairF (Pr1F t) (Pr2F t)).

Definition RawTmF_hrel
           {B : UU}
           (Γ A : TyF B)
  : hrel (RawTmF Γ A)
  := λ t₁ t₂, ∥ TermEqF t₁ t₂ ∥.

Proposition iseqrel_RawTmF_hrel
            {B : UU}
            (Γ A : TyF B)
  : iseqrel (RawTmF_hrel Γ A).
Proof.
  repeat split.
  - intros t₁ t₂ t₃.
    use factor_through_squash.
    {
      use impred.
      intro.
      apply propproperty.
    }
    intros p.
    use factor_through_squash_hProp.
    intros q.
    apply hinhpr.
    exact (TransTermEqF p q).
  - intros t.
    apply hinhpr.
    exact (ReflTermEqF t).
  - intros t₁ t₂.
    use factor_through_squash_hProp.
    intro p.
    apply hinhpr.
    exact (SymTermEqF p).
Defined.

Definition RawTmF_eqrel
           {B : UU}
           (Γ A : TyF B)
  : eqrel (RawTmF Γ A).
Proof.
  use make_eqrel.
  - exact (RawTmF_hrel Γ A).
  - exact (iseqrel_RawTmF_hrel Γ A).
Defined.

(** * 3. Quotiented terms *)
Definition TmF {B : UU} (Γ A : TyF B) : hSet
  := setquotinset (RawTmF_eqrel Γ A).

Definition IdTmF
           {B : UU}
           (A : TyF B)
  : TmF A A.
Proof.
  use setquotpr.
  exact (IdF A).
Defined.

Definition SubstTmF
           {B : UU}
           {A₁ A₂ A₃ : TyF B}
  : TmF A₁ A₂ → TmF A₂ A₃ → TmF A₁ A₃.
Proof.
  use setquotuniv2'.
  - intros t₁ t₂.
    apply setquotpr.
    exact (SubstF t₁ t₂).
  - abstract
      (split ;
       [ intros s₁ s₂ p t ;
         revert p ;
         use factor_through_squash ; [ apply setproperty | ] ;
         intro p ;
         use iscompsetquotpr ;
         apply hinhpr ;
         refine (SubstEqF p _) ;
         apply ReflTermEqF
       | intros t₁ t₂ p s ;
         revert p ;
         use factor_through_squash ; [ apply setproperty | ] ;
         intro p ;
         use iscompsetquotpr ;
         apply hinhpr ;
         refine (SubstEqF _ p) ;
         apply ReflTermEqF ]).
Defined.

Definition TTTmF {B : UU} (Γ : TyF B) : TmF Γ 𝟙.
Proof.
  use setquotpr.
  exact (TTF _).
Defined.
           
Definition PairTmF
           {B : UU}
           {Γ A₁ A₂ : TyF B}
  : TmF Γ A₁ → TmF Γ A₂ → TmF Γ (A₁ ×h A₂).
Proof.
  use setquotuniv2'.
  - intros t₁ t₂.
    apply setquotpr.
    exact (PairF t₁ t₂).
  - abstract
      (split ;
       [ intros s₁ s₂ p t ;
         revert p ;
         use factor_through_squash ; [ apply setproperty | ] ;
         intro p ;
         use iscompsetquotpr ;
         apply hinhpr ;
         refine (PairEqF p _) ;
         apply ReflTermEqF
       | intros t₁ t₂ p s ;
         revert p ;
         use factor_through_squash ; [ apply setproperty | ] ;
         intro p ;
         use iscompsetquotpr ;
         apply hinhpr ;
         refine (PairEqF _ p) ;
         apply ReflTermEqF ]).
Defined.

Definition Pr1TmF
           {B : UU}
           {Γ A₁ A₂ : TyF B}
  : TmF Γ (A₁ ×h A₂) → TmF Γ A₁.
Proof.
  use setquotuniv.
  - intro t.
    apply setquotpr.
    exact (Pr1F t).
  - abstract
      (intros t₁ t₂ ;
       use factor_through_squash ; [ apply setproperty | ] ;
       intro p ;
       use iscompsetquotpr ;
       apply hinhpr ;
       exact (Pr1EqF p)).
Defined.

Definition Pr2TmF
           {B : UU}
           {Γ A₁ A₂ : TyF B}
  : TmF Γ (A₁ ×h A₂) → TmF Γ A₂.
Proof.
  use setquotuniv.
  - intro t.
    apply setquotpr.
    exact (Pr2F t).
  - abstract
      (intros t₁ t₂ ;
       use factor_through_squash ; [ apply setproperty | ] ;
       intro p ;
       use iscompsetquotpr ;
       apply hinhpr ;
       exact (Pr2EqF p)).
Defined.

Definition ZeroTmF {B : UU} (Γ : TyF B) : TmF Γ ℕ.
Proof.
  use setquotpr.
  exact ZeroF.
Defined.

Definition SuccTmF
           {B : UU}
           {Γ : TyF B}
  : TmF Γ ℕ → TmF Γ ℕ.
Proof.
  use setquotuniv.
  - intro t.
    apply setquotpr.
    exact (SuccF t).
  - abstract
      (intros t₁ t₂ ;
       use factor_through_squash ; [ apply setproperty | ] ;
       intro p ;
       use iscompsetquotpr ;
       apply hinhpr ;
       exact (SuccEqF p)).
Defined.
           
Notation "'var'" := IdTmF : holF.
Notation "t₁ [ t₂ ]tm" := (SubstTmF t₂ t₁) : holF.
Notation "'!!'" := (TTTmF _) : holF.
Notation "⟨ t₁ , t₂ ⟩" := (PairTmF t₁ t₂) : holF.
Notation "'π₁'" := Pr1TmF : holF.
Notation "'π₂'" := Pr2TmF : holF.

Proposition SubstTmF_IdF
            {B : UU}
            {Γ A : TyF B}
            (t : TmF Γ A)
  : t [ var _ ]tm = t.
Proof.
  revert t.
  use setquotunivprop'.
  {
    intro.
    apply setproperty.
  }
  intro t.
  use iscompsetquotpr.
  apply hinhpr.
  cbn.
  apply SubstIdF.
Qed.

Proposition IdF_SubstTmF
            {B : UU}
            {Γ A : TyF B}
            (t : TmF Γ A)
  : (var _) [ t ]tm = t.
Proof.
  revert t.
  use setquotunivprop'.
  {
    intro.
    apply setproperty.
  }
  intro t.
  use iscompsetquotpr.
  apply hinhpr.
  cbn.
  apply IdSubstF.
Qed.

Proposition TTTmF_SubstF
            {B : UU}
            {Γ₁ Γ₂ : TyF B}
            (s : TmF Γ₁ Γ₂)
  : !! [ s ]tm = !!.
Proof.
  revert s.
  use setquotunivprop'.
  {
    intro.
    apply setproperty.
  }
  intro s.
  use iscompsetquotpr.
  apply hinhpr.
  cbn.
  apply TTSubstF.
Qed.

Proposition PairTmF_SubstF
            {B : UU}
            {Γ₁ Γ₂ A₁ A₂ : TyF B}
            (s : TmF Γ₁ Γ₂)
            (t₁ : TmF Γ₂ A₁)
            (t₂ : TmF Γ₂ A₂)
  : ⟨ t₁ , t₂ ⟩ [ s ]tm = ⟨ t₁ [ s ]tm , t₂ [ s ]tm ⟩.
Proof.
  revert s.
  use setquotunivprop'.
  {
    intro.
    apply setproperty.
  }
  intro s.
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
  use iscompsetquotpr.
  apply hinhpr.
  cbn.
  apply PairSubstF.
Qed.

Proposition Pr1TmF_SubstF
            {B : UU}
            {Γ₁ Γ₂ A₁ A₂ : TyF B}
            (s : TmF Γ₁ Γ₂)
            (t : TmF Γ₂ (A₁ ×h A₂))
  : (π₁ t) [ s ]tm = π₁ (t [ s ]tm).
Proof.
  revert s.
  use setquotunivprop'.
  {
    intro.
    apply setproperty.
  }
  intro s.
  revert t.
  use setquotunivprop'.
  {
    intro.
    apply setproperty.
  }
  intro t.
  use iscompsetquotpr.
  apply hinhpr.
  cbn.
  apply Pr1SubstF.
Qed.

Proposition Pr2TmF_SubstF
            {B : UU}
            {Γ₁ Γ₂ A₁ A₂ : TyF B}
            (s : TmF Γ₁ Γ₂)
            (t : TmF Γ₂ (A₁ ×h A₂))
  : (π₂ t) [ s ]tm = π₂ (t [ s ]tm).
Proof.
  revert s.
  use setquotunivprop'.
  {
    intro.
    apply setproperty.
  }
  intro s.
  revert t.
  use setquotunivprop'.
  {
    intro.
    apply setproperty.
  }
  intro t.
  use iscompsetquotpr.
  apply hinhpr.
  cbn.
  apply Pr2SubstF.
Qed.

Proposition ZeroTmF_SubstF
            {B : UU}
            {Γ₁ Γ₂ : TyF B}
            (s : TmF Γ₁ Γ₂)
  : (ZeroTmF _) [ s ]tm = ZeroTmF _.
Proof.
  revert s.
  use setquotunivprop'.
  {
    intro.
    apply setproperty.
  }
  intro s.
  use iscompsetquotpr.
  apply hinhpr.
  cbn.
  apply ZSubstF.
Qed.

Proposition SuccTmF_SubstF
            {B : UU}
            {Γ₁ Γ₂ : TyF B}
            (s : TmF Γ₁ Γ₂)
            (t : TmF Γ₂ ℕ)
  : (SuccTmF t) [ s ]tm = SuccTmF (t [ s ]tm).
Proof.
  revert s.
  use setquotunivprop'.
  {
    intro.
    apply setproperty.
  }
  intro s.
  revert t.
  use setquotunivprop'.
  {
    intro.
    apply setproperty.
  }
  intro t.
  use iscompsetquotpr.
  apply hinhpr.
  cbn.
  apply SSubstF.
Qed.

Proposition PairPr1TmF
            {B : UU}
            {Γ A₁ A₂ : TyF B}
            (t₁ : TmF Γ A₁)
            (t₂ : TmF Γ A₂)
  : π₁ ⟨ t₁ , t₂ ⟩ = t₁.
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
  use iscompsetquotpr.
  apply hinhpr.
  cbn.
  apply PairPr1F.
Qed.

Proposition PairPr2TmF
            {B : UU}
            {Γ A₁ A₂ : TyF B}
            (t₁ : TmF Γ A₁)
            (t₂ : TmF Γ A₂)
  : π₂ ⟨ t₁ , t₂ ⟩ = t₂.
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
  use iscompsetquotpr.
  apply hinhpr.
  cbn.
  apply PairPr2F.
Qed.

Proposition TTTmEqF
            {B : UU}
            {Γ : TyF B}
            (t : TmF Γ 𝟙)
  : t = !!.
Proof.
  revert t.
  use setquotunivprop'.
  {
    intro.
    apply setproperty.
  }
  intro t.
  use iscompsetquotpr.
  apply hinhpr.
  cbn.
  apply TTEqF.
Qed.

Proposition PairEtaTmF
            {B : UU}
            {Γ A₁ A₂ : TyF B}
            (t : TmF Γ (A₁ ×h A₂))
  : t = ⟨ π₁ t , π₂ t ⟩.
Proof.
  revert t.
  use setquotunivprop'.
  {
    intro.
    apply setproperty.
  }
  intro t.
  use iscompsetquotpr.
  apply hinhpr.
  cbn.
  apply PairEtaF.
Qed.

Proposition CompSubstTmF
            {B : UU}
            {Γ₁ Γ₂ Γ₃ A : TyF B}
            (s₁ : TmF Γ₁ Γ₂)
            (s₂ : TmF Γ₂ Γ₃)
            (t : TmF Γ₃ A)
  : t [ s₂ [ s₁ ]tm ]tm = (t [ s₂ ]tm) [ s₁ ]tm.
Proof.
  revert s₁.
  use setquotunivprop'.
  {
    intro.
    apply setproperty.
  }
  intro s₁.
  revert s₂.
  use setquotunivprop'.
  {
    intro.
    apply setproperty.
  }
  intro s₂.
  revert t.
  use setquotunivprop'.
  {
    intro.
    apply setproperty.
  }
  intro t.
  use iscompsetquotpr.
  apply hinhpr.
  cbn.
  apply CompSubstF.
Qed.

Definition TmF_sub_pr_4_1
           {B : UU}
           {A₁ A₂ A₃ A₄ : TyF B}
  : TmF (((A₁ ×h A₂) ×h A₃) ×h A₄) A₁
  := π₁ (π₁ (π₁ (var _))).

Definition TmF_sub_pr_4_2
           {B : UU}
           {A₁ A₂ A₃ A₄ : TyF B}
  : TmF (((A₁ ×h A₂) ×h A₃) ×h A₄) A₂
  := π₂ (π₁ (π₁ (var _))).

Definition TmF_sub_pr_4_3
           {B : UU}
           {A₁ A₂ A₃ A₄ : TyF B}
  : TmF (((A₁ ×h A₂) ×h A₃) ×h A₄) A₃
  := π₂ (π₁ (var _)).

Definition TmF_sub_pr_4_4
           {B : UU}
           {A₁ A₂ A₃ A₄ : TyF B}
  : TmF (((A₁ ×h A₂) ×h A₃) ×h A₄) A₄
  := π₂ (var _).

(** * 4. Formulas *)
Inductive FormF {B : UU} : TyF B → UU :=
| TruthF : ∏ (Γ : TyF B), FormF Γ
| FalsityF : ∏ (Γ : TyF B), FormF Γ
| ConjF : ∏ {Γ : TyF B}, FormF Γ → FormF Γ → FormF Γ
| DisjF : ∏ {Γ : TyF B}, FormF Γ → FormF Γ → FormF Γ
| ImplF : ∏ {Γ : TyF B}, FormF Γ → FormF Γ → FormF Γ
| ForallF : ∏ {Γ : TyF B} (A : TyF B), FormF (Γ ×h A) → FormF Γ
| ExistsF : ∏ {Γ : TyF B} (A : TyF B), FormF (Γ ×h A) → FormF Γ
| EqualF : ∏ {Γ A : TyF B}, TmF Γ A → TmF Γ A → FormF Γ
| InF : ∏ {Γ A : TyF B}, TmF Γ A → TmF Γ (ℙ A) → FormF Γ
| FunEq : ∏ {Γ A₁ A₂ : TyF B}, TmF Γ (A₁ ⟶ A₂) → TmF Γ A₁ → TmF Γ A₂ → FormF Γ.

Notation "⊤" := (TruthF _) : holF.
Notation "⊥" := (FalsityF _) : holF.
Notation "φ ∧ ψ" := (ConjF φ ψ) : holF.
Notation "φ ∨ ψ" := (DisjF φ ψ) : holF.
Notation "φ ⇒ ψ" := (ImplF φ ψ) : holF.
Notation "∀h φ" := (ForallF _ φ) : holF.
Notation "∃h φ" := (ExistsF _ φ) : holF.
Notation "t₁ ≡ t₂" := (EqualF t₁ t₂) : holF.
Notation "t ∈ f" := (InF t f) : holF.

Definition neg_FormF
           {B : UU}
           {Γ : TyF B}
           (φ : FormF Γ)
  : FormF Γ
  := φ ⇒ ⊥.

Notation "¬ φ" := (neg_FormF φ) : holF.

Definition iff_FormF
           {B : UU}
           {Γ : TyF B}
           (φ ψ : FormF Γ)
  : FormF Γ
  := (φ ⇒ ψ) ∧ (ψ ⇒ φ).

Notation "φ ⇔ ψ" := (iff_FormF φ ψ) : holF.

Definition subst_FormF
           {B : UU}
           {Γ₁ Γ₂ : TyF B}
           (s : TmF Γ₁ Γ₂)
           (φ : FormF Γ₂)
  : FormF Γ₁.
Proof.
  revert Γ₁ s.
  induction φ as [ Γ₂ | Γ₂
                 | Γ₂ φ IHφ ψ IHψ | Γ₂ φ IHφ ψ IHψ  | Γ₂ φ IHφ ψ IHψ
                 | Γ₂ A φ IHφ | Γ₂ A φ IHφ
                 | Γ₂ A t₁ t₂
                 | Γ₂ A t₁ t₂
                 | Γ₂ A₁ A₂ f t₁ t₂ ] ; intros Γ₁ s.
  - exact (TruthF _).
  - exact (FalsityF _).
  - exact (ConjF (IHφ Γ₁ s) (IHψ Γ₁ s)).
  - exact (DisjF (IHφ Γ₁ s) (IHψ Γ₁ s)).
  - exact (ImplF (IHφ Γ₁ s) (IHψ Γ₁ s)).
  - exact (ForallF A (IHφ _ (⟨ s [ π₁ (var _) ]tm , π₂ (var _) ⟩))).
  - exact (ExistsF A (IHφ _ (⟨ s [ π₁ (var _) ]tm , π₂ (var _) ⟩))).
  - exact (EqualF (t₁ [ s ]tm) (t₂ [ s ]tm)).
  - exact (InF (t₁ [ s ]tm) (t₂ [ s ]tm)).
  - exact (FunEq (f [ s ]tm) (t₁ [ s ]tm) (t₂ [ s ]tm)).
Defined.

Notation "φ [ s ]" := (subst_FormF s φ) : holF.

Proposition IdSubstF_eq
            {B : UU}
            (A₁ A₂ : TyF B)
  : ⟨ (var A₁) [ π₁ (var (A₁ ×h A₂)) ]tm , π₂ (var (A₁ ×h A₂)) ⟩
    =
    var (A₁ ×h A₂).
Proof.
  refine (_ @ !(PairEtaTmF _)).
  apply maponpaths_2.
  apply IdF_SubstTmF.
Qed.
  
Proposition subst_FormF_id
            {B : UU}
            {Γ : TyF B}
            (φ : FormF Γ)
  : φ [ IdTmF _ ]= φ.
Proof.
  induction φ as [ Γ | Γ
                 | Γ φ IHφ ψ IHψ | Γ φ IHφ ψ IHψ  | Γ φ IHφ ψ IHψ
                 | Γ A φ IHφ | Γ A φ IHφ
                 | Γ A t₁ t₂
                 | Γ A t₁ t₂
                 | Γ₂ A₁ A₂ f t₁ t₂ ].
  - apply idpath.
  - apply idpath.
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
    apply maponpaths.
    refine (_ @ IHφ).
    apply maponpaths_2.
    apply IdSubstF_eq.
  - simpl.
    apply maponpaths.
    refine (_ @ IHφ).
    apply maponpaths_2.
    apply IdSubstF_eq.
  - simpl.
    rewrite !SubstTmF_IdF.
    apply idpath.
  - simpl.
    rewrite !SubstTmF_IdF.
    apply idpath.
  - simpl.
    rewrite !SubstTmF_IdF.
    apply idpath.
Qed.

Proposition CompSubstF_eq
            {B : UU}
            {Γ₁ Γ₂ Γ₃ A : TyF B}
            (s₁ : TmF Γ₁ Γ₂)
            (s₂ : TmF Γ₂ Γ₃)
  : ⟨ (s₂ [ s₁ ]tm) [ π₁ (var (_ ×h A)) ]tm , π₂ (var (_ ×h _)) ⟩
    =
    ⟨ s₂ [ π₁ (var (_ ×h _)) ]tm, π₂ (var (_ ×h _)) ⟩
      [ ⟨ s₁ [ π₁ (var (_ ×h _)) ]tm , π₂ (var (_ ×h _)) ⟩ ]tm.
Proof.
  rewrite PairTmF_SubstF.
  rewrite Pr2TmF_SubstF.
  rewrite IdF_SubstTmF.
  rewrite PairPr2TmF.
  apply maponpaths_2.
  rewrite <- !CompSubstTmF.
  rewrite !Pr1TmF_SubstF.
  rewrite IdF_SubstTmF.
  rewrite PairPr1TmF.
  apply idpath.
Qed.
  
Proposition subst_FormF_comp
            {B : UU}
            {Γ₁ Γ₂ Γ₃ : TyF B}
            (s₁ : TmF Γ₁ Γ₂)
            (s₂ : TmF Γ₂ Γ₃)
            (φ : FormF Γ₃)
  : φ [ s₂ [ s₁ ]tm ] = (φ [ s₂ ]) [ s₁ ].
Proof.
  revert Γ₁ Γ₂ s₁ s₂.
  induction φ as [ Γ₃ | Γ₃
                 | Γ₃ φ IHφ ψ IHψ | Γ₃ φ IHφ ψ IHψ  | Γ₃ φ IHφ ψ IHψ
                 | Γ₃ A φ IHφ | Γ₃ A φ IHφ
                 | Γ₃ A t₁ t₂
                 | Γ₃ A t₁ t₂
                 | Γ₃ A₁ A₂ f t₁ t₂ ] ;
    simpl ;
    intros Γ₁ Γ₂ s₁ s₂.
  - apply idpath.
  - apply idpath.
  - rewrite IHφ, IHψ.
    apply idpath.
  - rewrite IHφ, IHψ.
    apply idpath.
  - rewrite IHφ, IHψ.
    apply idpath.
  - apply maponpaths.
    refine (_ @ IHφ _ _ _ _).
    apply maponpaths_2.
    apply CompSubstF_eq.
  - apply maponpaths.
    refine (_ @ IHφ _ _ _ _).
    apply maponpaths_2.
    apply CompSubstF_eq.
  - rewrite !CompSubstTmF.
    apply idpath.
  - rewrite !CompSubstTmF.
    apply idpath.
  - rewrite !CompSubstTmF.
    apply idpath.
Qed.

(*
(** * 5. The provability relation *)
Inductive PrfF {B : UU} : ∏ {Γ : TyF B}, FormF Γ → FormF Γ → UU :=
| HypF : ∏ {Γ : TyF B}
           (φ : FormF Γ),
    PrfF φ φ
| CutF : ∏ {Γ : TyF B}
           {φ ψ χ : FormF Γ},
    PrfF φ ψ
    → PrfF ψ χ
    → PrfF φ χ
| SubstPrfF : ∏ {Γ₁ Γ₂ : TyF B}
                (s : TmF Γ₁ Γ₂)
                {φ ψ : FormF Γ₂}
                (p : PrfF φ ψ),
    PrfF (φ [ s ]) (ψ [ s ])
| TruthIntroF : ∏ {Γ : TyF B}
                  (Δ : FormF Γ),
    PrfF Δ ⊤
| FalseElimF : ∏ {Γ : TyF B}
                 {Δ φ : FormF Γ},
    PrfF Δ ⊥
    → PrfF Δ φ
| ConjIntroF : ∏ {Γ : TyF B}
                 {Δ φ₁ φ₂ : FormF Γ},
    PrfF Δ φ₁
    → PrfF Δ φ₂
    → PrfF Δ (φ₁ ∧ φ₂)
| ConjElimLF : ∏ {Γ : TyF B}
                 {Δ φ₁ φ₂ : FormF Γ},
    PrfF Δ (φ₁ ∧ φ₂)
    → PrfF Δ φ₁
| ConjElimRF : ∏ {Γ : TyF B}
                 {Δ φ₁ φ₂ : FormF Γ},
    PrfF Δ (φ₁ ∧ φ₂)
    → PrfF Δ φ₂
| DisjIntroLF : ∏ {Γ : TyF B}
                  {Δ φ₁ φ₂ : FormF Γ},
    PrfF Δ φ₁
    → PrfF Δ (φ₁ ∨ φ₂)
| DisjIntroRF : ∏ {Γ : TyF B}
                  {Δ φ₁ φ₂ : FormF Γ},
    PrfF Δ φ₂
    → PrfF Δ (φ₁ ∨ φ₂)
| DisjElimF : ∏ {Γ : TyF B}
                {Δ φ₁ φ₂ ψ : FormF Γ},
    PrfF Δ (φ₁ ∨ φ₂)
    → PrfF (Δ ∧ φ₁) ψ
    → PrfF (Δ ∧ φ₂) ψ
    → PrfF Δ ψ
| ImplIntroF : ∏ {Γ : TyF B}
                 {Δ φ ψ : FormF Γ},
    PrfF (Δ ∧ φ) ψ
    → PrfF Δ (φ ⇒ ψ)
| ImplElimF : ∏ {Γ : TyF B}
                {Δ φ ψ : FormF Γ},
    PrfF Δ φ
    → PrfF Δ (φ ⇒ ψ)
    → PrfF Δ ψ
| ForallIntroF : ∏ {Γ A : TyF B}
                   {Δ : FormF Γ}
                   {φ : FormF (Γ ×h A)},
    PrfF (Δ [ π₁ (var _) ]) φ
    → PrfF Δ (∀h φ)
| ForallElimF : ∏ {Γ A : TyF B}
                  {Δ : FormF Γ}
                  {φ : FormF (Γ ×h A)}
                  (t : TmF Γ A),
    PrfF Δ (∀h φ)
    → PrfF Δ (φ [ ⟨ var _ , t ⟩ ])
| ExistsIntroF : ∏ {Γ A : TyF B}
                   {Δ : FormF Γ}
                   {φ : FormF (Γ ×h A)}
                   (t : TmF Γ A),
    PrfF Δ (φ [ ⟨ var _ , t ⟩ ])
    → PrfF Δ (∃h φ)
| ExistsElimF : ∏ {Γ A : TyF B}
                  {Δ ψ : FormF Γ}
                  {φ : FormF (Γ ×h A)},
    PrfF Δ (∃h φ)
    → PrfF (Δ [ π₁ (var _) ] ∧ φ) (ψ [ π₁ (var _) ])
    → PrfF Δ ψ
| EqIntroF : ∏ {Γ A : TyF B}
               (Δ : FormF Γ)
               (t : TmF Γ A),
    PrfF Δ (t ≡ t)
| EqElimF : ∏ {Γ A : TyF B}
              {Δ : FormF Γ}
              {φ : FormF (Γ ×h A)}
              {t₁ t₂ : TmF Γ A},
    PrfF Δ (t₁ ≡ t₂)
    → PrfF Δ (φ [ ⟨ var _ , t₁ ⟩ ])
    → PrfF Δ (φ [ ⟨ var _ , t₂ ⟩ ])
| ZSNeqF : ∏ {Γ : TyF B}
             (Δ : FormF Γ)
             (n : TmF Γ ℕ),
    PrfF Δ (¬ (SuccTmF n ≡ ZeroTmF _))
| SInjF : ∏ {Γ : TyF B}
            (Δ : FormF Γ)
            (n m : TmF Γ ℕ),
    PrfF Δ (SuccTmF n ≡ SuccTmF m)
    → PrfF Δ (n ≡ m)
| CAF : ∏ {A Γ : TyF B}
          (R : FormF (A ×h Γ)),
    PrfF
      (⊤ : FormF 𝟙)
      (∀h (∃h (∀h (TmF_sub_pr_4_4 ∈ TmF_sub_pr_4_3
                     ⇔
                     R [ ⟨ TmF_sub_pr_4_4 , TmF_sub_pr_4_2 ⟩ ])))).
| LA : ∏ {A₁ A₂ Γ : TyF B}
         (t : TmF (Γ ×h A₁) A₂),
    PrfF
      (⊤ : FormF Γ)
      (∃h
      
(* add LA, which is lambda abstraction *)

Notation " Δ ⊢ φ" := (PrfF Δ φ) : holF.
 *)
