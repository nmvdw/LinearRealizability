(**

 A basic version of higher-order logic

 Our goal is to develop a language for weak triposes with a natural numbers type. In
 that language, we have the following type formers:
 - Unit (denoted by `𝟙`)
 - Powerset (denoted by `ℙ`)
 - Product types (denoted by `×h`)
 - Natural numbers (denoted by `ℕ`)
 - Base types
 We have a single term of type `𝟙`, which we denote by `!!`. The terms related to `×h`
 are the usual pairing and projection operators. The terms of type `ℕ` are zero and
 the successor. Surprisingly, we do not have any term formers to give us terms of the
 powerset type. Instead, we can only use the powerset type to construct formulas. In
 addition, we have an axiom (called CA) that postulates the existence of terms in the
 powerset. However, we can only acquire these terms by doing elimination on the
 existential quantifier. Terms are quotiented by the usual β-conversion relation.

 Our language also comes with formulas, and we have the usual connectives from predicate
 logic. Specifically, we have the truth formula (`⊤`), falsity (`⊥`), conjunction (`∧`),
 disjunction (`∨`), implication (`⇒`), universal quantification (`∀h`), existential
 quantification (`∃h`), and equality (`≡`). Since we have powerset types, we also have
 an additional connective, namely `∈` representing the usual membership relation.

 We also define the provability relation. While most of the rules are standard, there are
 a couple of interesting aspects. A key axiom is CA, which allows us to take comprehensions.
 We can only acquire terms of the powerset type via the axiom CA, because we do not have
 any term formers for `ℙ`. Instead, we must use elimination for the existential quantifier.
 We also do not assume induction for `ℕ`, since we do not assume that in general in weak
 triposes (or triposes, as a matter of fact). The purpose of this type `ℕ` is that we can
 use it to construct the natural numbers object in the associated topos. We construct the
 NNO in a rather clever way: we define the partial equivalence relation in such a way that
 we restrict ourselves to all natural numbers that satisfy the induction axiom. As a
 consequence, it is not necessary that induction holds for `ℕ` in the tripos. However, this
 does affect the translation from the topos (arising from the tripos-to-topos construction)
 to the tripos. If we translate statements in higher-order logic from the associated topos
 back to the tripos, we will get explicit assumptions that induction holds for variables of
 the natural number type.

 There is a reason why we look at weak triposes rather than triposes. The difference between
 these two notions is that in triposes, we have a term former that allows us to construct
 terms of the powerset type, namely comprehension. Comprehension gives us terms of the
 powerset type given from formulas. However, this comprehension operation creates a mutual
 dependency: terms depend on formulas (via comprehension) and formulas depend on terms (via
 equality). In a weak tripos, there is no such mutual dependency, since the comprehension
 operation is an axiom rather than an operation on terms.

 Content
 1. Syntactic types
 2. Terms
 3. Quotiented terms
 4. Formulas
 5. The provability relation

 *)
Require Import UniMath.MoreFoundations.All.
Require Import UniMath.CategoryTheory.Core.Prelude.
Require Import UniMath.CategoryTheory.DisplayedCats.Core.
Require Import UniMath.CategoryTheory.Hyperdoctrines.Hyperdoctrine.
Require Import UniMath.CategoryTheory.Hyperdoctrines.HyperdoctrineNat.
Require Import UniMath.CategoryTheory.Hyperdoctrines.FirstOrderHyperdoctrine.
Require Import UniMath.CategoryTheory.Hyperdoctrines.Tripos.

Declare Scope hol.
Delimit Scope hol with hol.

Local Open Scope hol.

(** * 1. Syntactic types *)
Inductive Ty (B : UU) : UU :=
| Base : B → Ty B
| Unit : Ty B
| Nat : Ty B
| Pow : Ty B → Ty B
| Prod : Ty B → Ty B → Ty B.

Arguments Base {B} _.
Arguments Unit {B}.
Arguments Nat {B}.
Arguments Pow {B} _.
Arguments Prod {B} _ _.

Notation "'ℕ'" := Nat : hol.
Notation "'𝟙'" := Unit : hol.
Notation "'ℙ'" := Pow : hol.
Notation "A ×h B" := (Prod A B) : hol.

(** * 2. Terms *)
Inductive RawTm {B : UU} : Ty B → Ty B → UU :=
| Id : ∏ (A : Ty B), RawTm A A
| Subst : ∏ {A₁ A₂ A₃ : Ty B}, RawTm A₁ A₂ → RawTm A₂ A₃ → RawTm A₁ A₃
| TT : ∏ (Γ : Ty B), RawTm Γ 𝟙
| Pair : ∏ {Γ A₁ A₂ : Ty B}, RawTm Γ A₁ → RawTm Γ A₂ → RawTm Γ (A₁ ×h A₂)
| Pr1 : ∏ {Γ A₁ A₂ : Ty B}, RawTm Γ (A₁ ×h A₂) → RawTm Γ A₁
| Pr2 : ∏ {Γ A₁ A₂ : Ty B}, RawTm Γ (A₁ ×h A₂) → RawTm Γ A₂
| Zero : ∏ {Γ : Ty B}, RawTm Γ ℕ
| Succ : ∏ {Γ : Ty B}, RawTm Γ ℕ → RawTm Γ ℕ.
                                                                                             
Inductive TermEq {B : UU} : ∏ {Γ A : Ty B}, RawTm Γ A → RawTm Γ A → UU :=
(** Structural equalities *)
| ReflTermEq : ∏ {Γ A : Ty B}
                 (t : RawTm Γ A),
    TermEq t t
| SymTermEq : ∏ {Γ A : Ty B}
                {t₁ t₂ : RawTm Γ A}
                (p : TermEq t₁ t₂),
    TermEq t₂ t₁
| TransTermEq : ∏ {Γ A : Ty B}
                  {t₁ t₂ t₃ : RawTm Γ A}
                  (p : TermEq t₁ t₂)
                  (q : TermEq t₂ t₃),
    TermEq t₁ t₃
(** Congruence equations *)
| SubstEq : ∏ {A₁ A₂ A₃ : Ty B}
              {s₁ s₂ : RawTm A₁ A₂}
              {t₁ t₂ : RawTm A₂ A₃}
              (p : TermEq s₁ s₂)
              (q : TermEq t₁ t₂),
    TermEq (Subst s₁ t₁) (Subst s₂ t₂)
| PairEq : ∏ {Γ A₁ A₂ : Ty B}
             {t₁ t₁' : RawTm Γ A₁}
             {t₂ t₂' : RawTm Γ A₂}
             (p : TermEq t₁ t₁')
             (q : TermEq t₂ t₂'),
    TermEq (Pair t₁ t₂) (Pair t₁' t₂')
| Pr1Eq : ∏ {Γ A₁ A₂ : Ty B}
            {t₁ t₁' : RawTm Γ (A₁ ×h A₂)}
            (p : TermEq t₁ t₁'),
    TermEq (Pr1 t₁) (Pr1 t₁')
| Pr2Eq : ∏ {Γ A₁ A₂ : Ty B}
            {t₁ t₁' : RawTm Γ (A₁ ×h A₂)}
            (p : TermEq t₁ t₁'),
    TermEq (Pr2 t₁) (Pr2 t₁')
| SuccEq : ∏ {Γ : Ty B}
             {t₁ t₁' : RawTm Γ ℕ}
             (p : TermEq t₁ t₁'),
    TermEq (Succ t₁) (Succ t₁')
(** Structural equations *)
| IdSubst : ∏ {Γ₁ Γ₂ : Ty B}
              (s : RawTm Γ₁ Γ₂),
    TermEq (Subst s (Id _)) s
| SubstId : ∏ {Γ₁ Γ₂ : Ty B}
              (s : RawTm Γ₁ Γ₂),
    TermEq (Subst (Id _) s) s
| CompSubst : ∏ {Γ₁ Γ₂ Γ₃ A : Ty B}
                (s₁ : RawTm Γ₁ Γ₂)
                (s₂ : RawTm Γ₂ Γ₃)
                (t : RawTm Γ₃ A),
    TermEq (Subst (Subst s₁ s₂) t) (Subst s₁ (Subst s₂ t))
(** Substitution equations *)
| TTSubst : ∏ {Γ₁ Γ₂ : Ty B}
              (s : RawTm Γ₁ Γ₂),
    TermEq (Subst s (TT _)) (TT _)
| PairSubst : ∏ {Γ₁ Γ₂ A₁ A₂ : Ty B}
                (s : RawTm Γ₁ Γ₂)
                (t₁ : RawTm Γ₂ A₁)
                (t₂ : RawTm Γ₂ A₂),
    TermEq (Subst s (Pair t₁ t₂)) (Pair (Subst s t₁) (Subst s t₂))
| Pr1Subst : ∏ {Γ₁ Γ₂ A₁ A₂ : Ty B}
               (s : RawTm Γ₁ Γ₂)
               (t : RawTm Γ₂ (A₁ ×h A₂)),
    TermEq (Subst s (Pr1 t)) (Pr1 (Subst s t))
| Pr2Subst : ∏ {Γ₁ Γ₂ A₁ A₂ : Ty B}
               (s : RawTm Γ₁ Γ₂)
               (t : RawTm Γ₂ (A₁ ×h A₂)),
    TermEq (Subst s (Pr2 t)) (Pr2 (Subst s t))
| ZSubst : ∏ {Γ₁ Γ₂ : Ty B}
             (s : RawTm Γ₁ Γ₂),
    TermEq (Subst s Zero) Zero
| SSubst : ∏ {Γ₁ Γ₂ : Ty B}
             (s : RawTm Γ₁ Γ₂)
             (n : RawTm Γ₂ ℕ),
    TermEq (Subst s (Succ n)) (Succ (Subst s n))
(** β-equalities *)
| PairPr1 : ∏ {Γ A₁ A₂ : Ty B}
              (t₁ : RawTm Γ A₁)
              (t₂ : RawTm Γ A₂),
    TermEq (Pr1 (Pair t₁ t₂)) t₁
| PairPr2 : ∏ {Γ A₁ A₂ : Ty B}
              (t₁ : RawTm Γ A₁)
              (t₂ : RawTm Γ A₂),
    TermEq (Pr2 (Pair t₁ t₂)) t₂
(** η-equalities *)
| TTEq : ∏ {Γ : Ty B}
           (t : RawTm Γ 𝟙),
    TermEq t (TT _)
| PairEta : ∏ {Γ A₁ A₂ : Ty B}
              (t : RawTm Γ (A₁ ×h A₂)),
    TermEq t (Pair (Pr1 t) (Pr2 t)).

Definition RawTm_hrel
           {B : UU}
           (Γ A : Ty B)
  : hrel (RawTm Γ A)
  := λ t₁ t₂, ∥ TermEq t₁ t₂ ∥.

Proposition iseqrel_RawTm_hrel
            {B : UU}
            (Γ A : Ty B)
  : iseqrel (RawTm_hrel Γ A).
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
    exact (TransTermEq p q).
  - intros t.
    apply hinhpr.
    exact (ReflTermEq t).
  - intros t₁ t₂.
    use factor_through_squash_hProp.
    intro p.
    apply hinhpr.
    exact (SymTermEq p).
Defined.

Definition RawTm_eqrel
           {B : UU}
           (Γ A : Ty B)
  : eqrel (RawTm Γ A).
Proof.
  use make_eqrel.
  - exact (RawTm_hrel Γ A).
  - exact (iseqrel_RawTm_hrel Γ A).
Defined.

(** * 3. Quotiented terms *)
Definition Tm {B : UU} (Γ A : Ty B) : hSet
  := setquotinset (RawTm_eqrel Γ A).

Definition IdTm
           {B : UU}
           (A : Ty B)
  : Tm A A.
Proof.
  use setquotpr.
  exact (Id A).
Defined.

Definition SubstTm
           {B : UU}
           {A₁ A₂ A₃ : Ty B}
  : Tm A₁ A₂ → Tm A₂ A₃ → Tm A₁ A₃.
Proof.
  use setquotuniv2'.
  - intros t₁ t₂.
    apply setquotpr.
    exact (Subst t₁ t₂).
  - abstract
      (split ;
       [ intros s₁ s₂ p t ;
         revert p ;
         use factor_through_squash ; [ apply setproperty | ] ;
         intro p ;
         use iscompsetquotpr ;
         apply hinhpr ;
         refine (SubstEq p _) ;
         apply ReflTermEq
       | intros t₁ t₂ p s ;
         revert p ;
         use factor_through_squash ; [ apply setproperty | ] ;
         intro p ;
         use iscompsetquotpr ;
         apply hinhpr ;
         refine (SubstEq _ p) ;
         apply ReflTermEq ]).
Defined.

Definition TTTm {B : UU} (Γ : Ty B) : Tm Γ 𝟙.
Proof.
  use setquotpr.
  exact (TT _).
Defined.
           
Definition PairTm
           {B : UU}
           {Γ A₁ A₂ : Ty B}
  : Tm Γ A₁ → Tm Γ A₂ → Tm Γ (A₁ ×h A₂).
Proof.
  use setquotuniv2'.
  - intros t₁ t₂.
    apply setquotpr.
    exact (Pair t₁ t₂).
  - abstract
      (split ;
       [ intros s₁ s₂ p t ;
         revert p ;
         use factor_through_squash ; [ apply setproperty | ] ;
         intro p ;
         use iscompsetquotpr ;
         apply hinhpr ;
         refine (PairEq p _) ;
         apply ReflTermEq
       | intros t₁ t₂ p s ;
         revert p ;
         use factor_through_squash ; [ apply setproperty | ] ;
         intro p ;
         use iscompsetquotpr ;
         apply hinhpr ;
         refine (PairEq _ p) ;
         apply ReflTermEq ]).
Defined.

Definition Pr1Tm
           {B : UU}
           {Γ A₁ A₂ : Ty B}
  : Tm Γ (A₁ ×h A₂) → Tm Γ A₁.
Proof.
  use setquotuniv.
  - intro t.
    apply setquotpr.
    exact (Pr1 t).
  - abstract
      (intros t₁ t₂ ;
       use factor_through_squash ; [ apply setproperty | ] ;
       intro p ;
       use iscompsetquotpr ;
       apply hinhpr ;
       exact (Pr1Eq p)).
Defined.

Definition Pr2Tm
           {B : UU}
           {Γ A₁ A₂ : Ty B}
  : Tm Γ (A₁ ×h A₂) → Tm Γ A₂.
Proof.
  use setquotuniv.
  - intro t.
    apply setquotpr.
    exact (Pr2 t).
  - abstract
      (intros t₁ t₂ ;
       use factor_through_squash ; [ apply setproperty | ] ;
       intro p ;
       use iscompsetquotpr ;
       apply hinhpr ;
       exact (Pr2Eq p)).
Defined.

Definition ZeroTm {B : UU} (Γ : Ty B) : Tm Γ ℕ.
Proof.
  use setquotpr.
  exact Zero.
Defined.

Definition SuccTm
           {B : UU}
           {Γ : Ty B}
  : Tm Γ ℕ → Tm Γ ℕ.
Proof.
  use setquotuniv.
  - intro t.
    apply setquotpr.
    exact (Succ t).
  - abstract
      (intros t₁ t₂ ;
       use factor_through_squash ; [ apply setproperty | ] ;
       intro p ;
       use iscompsetquotpr ;
       apply hinhpr ;
       exact (SuccEq p)).
Defined.
           
Notation "'var'" := IdTm : hol.
Notation "t₁ [ t₂ ]tm" := (SubstTm t₂ t₁) : hol.
Notation "'!!'" := (TTTm _) : hol.
Notation "⟨ t₁ , t₂ ⟩" := (PairTm t₁ t₂) : hol.
Notation "'π₁'" := Pr1Tm : hol.
Notation "'π₂'" := Pr2Tm : hol.

Proposition SubstTm_Id
            {B : UU}
            {Γ A : Ty B}
            (t : Tm Γ A)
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
  apply SubstId.
Qed.

Proposition Id_SubstTm
            {B : UU}
            {Γ A : Ty B}
            (t : Tm Γ A)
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
  apply IdSubst.
Qed.

Proposition TTTm_Subst
            {B : UU}
            {Γ₁ Γ₂ : Ty B}
            (s : Tm Γ₁ Γ₂)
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
  apply TTSubst.
Qed.

Proposition PairTm_Subst
            {B : UU}
            {Γ₁ Γ₂ A₁ A₂ : Ty B}
            (s : Tm Γ₁ Γ₂)
            (t₁ : Tm Γ₂ A₁)
            (t₂ : Tm Γ₂ A₂)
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
  apply PairSubst.
Qed.

Proposition Pr1Tm_Subst
            {B : UU}
            {Γ₁ Γ₂ A₁ A₂ : Ty B}
            (s : Tm Γ₁ Γ₂)
            (t : Tm Γ₂ (A₁ ×h A₂))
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
  apply Pr1Subst.
Qed.

Proposition Pr2Tm_Subst
            {B : UU}
            {Γ₁ Γ₂ A₁ A₂ : Ty B}
            (s : Tm Γ₁ Γ₂)
            (t : Tm Γ₂ (A₁ ×h A₂))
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
  apply Pr2Subst.
Qed.

Proposition ZeroTm_Subst
            {B : UU}
            {Γ₁ Γ₂ : Ty B}
            (s : Tm Γ₁ Γ₂)
  : (ZeroTm _) [ s ]tm = ZeroTm _.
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
  apply ZSubst.
Qed.

Proposition SuccTm_Subst
            {B : UU}
            {Γ₁ Γ₂ : Ty B}
            (s : Tm Γ₁ Γ₂)
            (t : Tm Γ₂ ℕ)
  : (SuccTm t) [ s ]tm = SuccTm (t [ s ]tm).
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
  apply SSubst.
Qed.

Proposition PairPr1Tm
            {B : UU}
            {Γ A₁ A₂ : Ty B}
            (t₁ : Tm Γ A₁)
            (t₂ : Tm Γ A₂)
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
  apply PairPr1.
Qed.

Proposition PairPr2Tm
            {B : UU}
            {Γ A₁ A₂ : Ty B}
            (t₁ : Tm Γ A₁)
            (t₂ : Tm Γ A₂)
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
  apply PairPr2.
Qed.

Proposition TTTmEq
            {B : UU}
            {Γ : Ty B}
            (t : Tm Γ 𝟙)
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
  apply TTEq.
Qed.

Proposition PairEtaTm
            {B : UU}
            {Γ A₁ A₂ : Ty B}
            (t : Tm Γ (A₁ ×h A₂))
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
  apply PairEta.
Qed.

Proposition CompSubstTm
            {B : UU}
            {Γ₁ Γ₂ Γ₃ A : Ty B}
            (s₁ : Tm Γ₁ Γ₂)
            (s₂ : Tm Γ₂ Γ₃)
            (t : Tm Γ₃ A)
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
  apply CompSubst.
Qed.

Definition Tm_sub_pr_4_1
           {B : UU}
           {A₁ A₂ A₃ A₄ : Ty B}
  : Tm (((A₁ ×h A₂) ×h A₃) ×h A₄) A₁
  := π₁ (π₁ (π₁ (var _))).

Definition Tm_sub_pr_4_2
           {B : UU}
           {A₁ A₂ A₃ A₄ : Ty B}
  : Tm (((A₁ ×h A₂) ×h A₃) ×h A₄) A₂
  := π₂ (π₁ (π₁ (var _))).

Definition Tm_sub_pr_4_3
           {B : UU}
           {A₁ A₂ A₃ A₄ : Ty B}
  : Tm (((A₁ ×h A₂) ×h A₃) ×h A₄) A₃
  := π₂ (π₁ (var _)).

Definition Tm_sub_pr_4_4
           {B : UU}
           {A₁ A₂ A₃ A₄ : Ty B}
  : Tm (((A₁ ×h A₂) ×h A₃) ×h A₄) A₄
  := π₂ (var _).

(** * 4. Formulas *)
Inductive Form {B : UU} : Ty B → UU :=
| Truth : ∏ (Γ : Ty B), Form Γ
| Falsity : ∏ (Γ : Ty B), Form Γ
| Conj : ∏ {Γ : Ty B}, Form Γ → Form Γ → Form Γ
| Disj : ∏ {Γ : Ty B}, Form Γ → Form Γ → Form Γ
| Impl : ∏ {Γ : Ty B}, Form Γ → Form Γ → Form Γ
| Forall : ∏ {Γ : Ty B} (A : Ty B), Form (Γ ×h A) → Form Γ
| Exists : ∏ {Γ : Ty B} (A : Ty B), Form (Γ ×h A) → Form Γ
| Equal : ∏ {Γ A : Ty B}, Tm Γ A → Tm Γ A → Form Γ
| In : ∏ {Γ A : Ty B}, Tm Γ A → Tm Γ (ℙ A) → Form Γ.

Notation "⊤" := (Truth _) : hol.
Notation "⊥" := (Falsity _) : hol.
Notation "φ ∧ ψ" := (Conj φ ψ) : hol.
Notation "φ ∨ ψ" := (Disj φ ψ) : hol.
Notation "φ ⇒ ψ" := (Impl φ ψ) : hol.
Notation "∀h φ" := (Forall _ φ) : hol.
Notation "∃h φ" := (Exists _ φ) : hol.
Notation "t₁ ≡ t₂" := (Equal t₁ t₂) : hol.
Notation "t ∈ f" := (In t f) : hol.

Definition neg_Form
           {B : UU}
           {Γ : Ty B}
           (φ : Form Γ)
  : Form Γ
  := φ ⇒ ⊥.

Notation "¬ φ" := (neg_Form φ) : hol.

Definition iff_Form
           {B : UU}
           {Γ : Ty B}
           (φ ψ : Form Γ)
  : Form Γ
  := (φ ⇒ ψ) ∧ (ψ ⇒ φ).

Notation "φ ⇔ ψ" := (iff_Form φ ψ) : hol.

Definition subst_Form
           {B : UU}
           {Γ₁ Γ₂ : Ty B}
           (s : Tm Γ₁ Γ₂)
           (φ : Form Γ₂)
  : Form Γ₁.
Proof.
  revert Γ₁ s.
  induction φ as [ Γ₂ | Γ₂
                 | Γ₂ φ IHφ ψ IHψ | Γ₂ φ IHφ ψ IHψ  | Γ₂ φ IHφ ψ IHψ
                 | Γ₂ A φ IHφ | Γ₂ A φ IHφ
                 | Γ₂ A t₁ t₂
                 | Γ₂ A t₁ t₂ ] ; intros Γ₁ s.
  - (* ⊤ *)
    exact (Truth _).
  - (* ⊥ *)
    exact (Falsity _).
  - (* ∧ *)
    exact (Conj (IHφ Γ₁ s) (IHψ Γ₁ s)).
  - (* ∨ *)
    exact (Disj (IHφ Γ₁ s) (IHψ Γ₁ s)).
  - (* ⇒ *)
    exact (Impl (IHφ Γ₁ s) (IHψ Γ₁ s)).
  - (* ∀h *)
    exact (Forall A (IHφ _ (⟨ s [ π₁ (var _) ]tm , π₂ (var _) ⟩))).
  - (* ∃h *)
    exact (Exists A (IHφ _ (⟨ s [ π₁ (var _) ]tm , π₂ (var _) ⟩))).
  - (* ≡ *)
    exact (Equal (t₁ [ s ]tm) (t₂ [ s ]tm)).
  - (* ∈ *)
    exact (In (t₁ [ s ]tm) (t₂ [ s ]tm)).
Defined.

Notation "φ [ s ]" := (subst_Form s φ) : hol.

Proposition IdSubst_eq
            {B : UU}
            (A₁ A₂ : Ty B)
  : ⟨ (var A₁) [ π₁ (var (A₁ ×h A₂)) ]tm , π₂ (var (A₁ ×h A₂)) ⟩
    =
    var (A₁ ×h A₂).
Proof.
  refine (_ @ !(PairEtaTm _)).
  apply maponpaths_2.
  apply Id_SubstTm.
Qed.
  
Proposition subst_Form_id
            {B : UU}
            {Γ : Ty B}
            (φ : Form Γ)
  : φ [ IdTm _ ]= φ.
Proof.
  induction φ as [ Γ | Γ
                 | Γ φ IHφ ψ IHψ | Γ φ IHφ ψ IHψ  | Γ φ IHφ ψ IHψ
                 | Γ A φ IHφ | Γ A φ IHφ
                 | Γ A t₁ t₂
                 | Γ A t₁ t₂ ].
  - (* ⊤ *)
    apply idpath.
  - (* ⊥ *)
    apply idpath.
  - (* ∧ *)
    simpl.
    rewrite IHφ, IHψ.
    apply idpath.
  - (* ∨ *)
    simpl.
    rewrite IHφ, IHψ.
    apply idpath.
  - (* ⇒ *)
    simpl.
    rewrite IHφ, IHψ.
    apply idpath.
  - (* ∀h *)
    simpl.
    apply maponpaths.
    refine (_ @ IHφ).
    apply maponpaths_2.
    apply IdSubst_eq.
  - (* ∃h *)
    simpl.
    apply maponpaths.
    refine (_ @ IHφ).
    apply maponpaths_2.
    apply IdSubst_eq.
  - (* ≡ *)
    simpl.
    rewrite !SubstTm_Id.
    apply idpath.
  - (* ∈ *)
    simpl.
    rewrite !SubstTm_Id.
    apply idpath.
Qed.

Proposition CompSubst_eq
            {B : UU}
            {Γ₁ Γ₂ Γ₃ A : Ty B}
            (s₁ : Tm Γ₁ Γ₂)
            (s₂ : Tm Γ₂ Γ₃)
  : ⟨ (s₂ [ s₁ ]tm) [ π₁ (var (_ ×h A)) ]tm , π₂ (var (_ ×h _)) ⟩
    =
    ⟨ s₂ [ π₁ (var (_ ×h _)) ]tm, π₂ (var (_ ×h _)) ⟩
      [ ⟨ s₁ [ π₁ (var (_ ×h _)) ]tm , π₂ (var (_ ×h _)) ⟩ ]tm.
Proof.
  rewrite PairTm_Subst.
  rewrite Pr2Tm_Subst.
  rewrite Id_SubstTm.
  rewrite PairPr2Tm.
  apply maponpaths_2.
  rewrite <- !CompSubstTm.
  rewrite !Pr1Tm_Subst.
  rewrite Id_SubstTm.
  rewrite PairPr1Tm.
  apply idpath.
Qed.
  
Proposition subst_Form_comp
            {B : UU}
            {Γ₁ Γ₂ Γ₃ : Ty B}
            (s₁ : Tm Γ₁ Γ₂)
            (s₂ : Tm Γ₂ Γ₃)
            (φ : Form Γ₃)
  : φ [ s₂ [ s₁ ]tm ] = (φ [ s₂ ]) [ s₁ ].
Proof.
  revert Γ₁ Γ₂ s₁ s₂.
  induction φ as [ Γ₃ | Γ₃
                 | Γ₃ φ IHφ ψ IHψ | Γ₃ φ IHφ ψ IHψ  | Γ₃ φ IHφ ψ IHψ
                 | Γ₃ A φ IHφ | Γ₃ A φ IHφ
                 | Γ₃ A t₁ t₂
                 | Γ₃ A t₁ t₂] ;
    simpl ;
    intros Γ₁ Γ₂ s₁ s₂.
  - (* ⊤ *)
    apply idpath.
  - (* ⊥ *)
    apply idpath.
  - (* ∧ *)
    rewrite IHφ, IHψ.
    apply idpath.
  - (* ∨ *)
    rewrite IHφ, IHψ.
    apply idpath.
  - (* ⇒ *)
    rewrite IHφ, IHψ.
    apply idpath.
  - (* ∀h *)
    apply maponpaths.
    refine (_ @ IHφ _ _ _ _).
    apply maponpaths_2.
    apply CompSubst_eq.
  - (* ∃h *)
    apply maponpaths.
    refine (_ @ IHφ _ _ _ _).
    apply maponpaths_2.
    apply CompSubst_eq.
  - (* ≡ *)
    rewrite !CompSubstTm.
    apply idpath.
  - (* ∈ *)
    rewrite !CompSubstTm.
    apply idpath.
Qed.

(** * 5. The provability relation *)
Inductive Prf {B : UU} : ∏ {Γ : Ty B}, Form Γ → Form Γ → UU :=
| Hyp : ∏ {Γ : Ty B}
          (φ : Form Γ),
    Prf φ φ
| Cut : ∏ {Γ : Ty B}
          {φ ψ χ : Form Γ},
    Prf φ ψ
    → Prf ψ χ
    → Prf φ χ
| SubstPrf : ∏ {Γ₁ Γ₂ : Ty B}
               (s : Tm Γ₁ Γ₂)
               {φ ψ : Form Γ₂}
               (p : Prf φ ψ),
    Prf (φ [ s ]) (ψ [ s ])
| TruthIntro : ∏ {Γ : Ty B}
                 (Δ : Form Γ),
    Prf Δ ⊤
| FalseElim : ∏ {Γ : Ty B}
                {Δ φ : Form Γ},
    Prf Δ ⊥
    → Prf Δ φ
| ConjIntro : ∏ {Γ : Ty B}
                {Δ φ₁ φ₂ : Form Γ},
    Prf Δ φ₁
    → Prf Δ φ₂
    → Prf Δ (φ₁ ∧ φ₂)
| ConjElimL : ∏ {Γ : Ty B}
                {Δ φ₁ φ₂ : Form Γ},
    Prf Δ (φ₁ ∧ φ₂)
    → Prf Δ φ₁
| ConjElimR : ∏ {Γ : Ty B}
                {Δ φ₁ φ₂ : Form Γ},
    Prf Δ (φ₁ ∧ φ₂)
    → Prf Δ φ₂
| DisjIntroL : ∏ {Γ : Ty B}
                 {Δ φ₁ φ₂ : Form Γ},
    Prf Δ φ₁
    → Prf Δ (φ₁ ∨ φ₂)
| DisjIntroR : ∏ {Γ : Ty B}
                 {Δ φ₁ φ₂ : Form Γ},
    Prf Δ φ₂
    → Prf Δ (φ₁ ∨ φ₂)
| DisjElim : ∏ {Γ : Ty B}
               {Δ φ₁ φ₂ ψ : Form Γ},
    Prf Δ (φ₁ ∨ φ₂)
    → Prf (Δ ∧ φ₁) ψ
    → Prf (Δ ∧ φ₂) ψ
    → Prf Δ ψ
| ImplIntro : ∏ {Γ : Ty B}
                {Δ φ ψ : Form Γ},
    Prf (Δ ∧ φ) ψ
    → Prf Δ (φ ⇒ ψ)
| ImplElim : ∏ {Γ : Ty B}
               {Δ φ ψ : Form Γ},
    Prf Δ φ
    → Prf Δ (φ ⇒ ψ)
    → Prf Δ ψ
| ForallIntro : ∏ {Γ A : Ty B}
                  {Δ : Form Γ}
                  {φ : Form (Γ ×h A)},
    Prf (Δ [ π₁ (var _) ]) φ
    → Prf Δ (∀h φ)
| ForallElim : ∏ {Γ A : Ty B}
                 {Δ : Form Γ}
                 {φ : Form (Γ ×h A)}
                 (t : Tm Γ A),
    Prf Δ (∀h φ)
    → Prf Δ (φ [ ⟨ var _ , t ⟩ ])
| ExistsIntro : ∏ {Γ A : Ty B}
                  {Δ : Form Γ}
                  {φ : Form (Γ ×h A)}
                  (t : Tm Γ A),
    Prf Δ (φ [ ⟨ var _ , t ⟩ ])
    → Prf Δ (∃h φ)
| ExistsElim : ∏ {Γ A : Ty B}
                 {Δ ψ : Form Γ}
                 {φ : Form (Γ ×h A)},
    Prf Δ (∃h φ)
    → Prf (Δ [ π₁ (var _) ] ∧ φ) (ψ [ π₁ (var _) ])
    → Prf Δ ψ
| EqIntro : ∏ {Γ A : Ty B}
              (Δ : Form Γ)
              (t : Tm Γ A),
    Prf Δ (t ≡ t)
| EqElim : ∏ {Γ A : Ty B}
             {Δ : Form Γ}
             {φ : Form (Γ ×h A)}
             {t₁ t₂ : Tm Γ A},
    Prf Δ (t₁ ≡ t₂)
    → Prf Δ (φ [ ⟨ var _ , t₁ ⟩ ])
    → Prf Δ (φ [ ⟨ var _ , t₂ ⟩ ])
| ZSNeq : ∏ {Γ : Ty B}
            (Δ : Form Γ)
            (n : Tm Γ ℕ),
    Prf Δ (¬ (SuccTm n ≡ ZeroTm _))
| SInj : ∏ {Γ : Ty B}
           (Δ : Form Γ)
           (n m : Tm Γ ℕ),
    Prf Δ (SuccTm n ≡ SuccTm m)
    → Prf Δ (n ≡ m)
| CA : ∏ {A Γ : Ty B}
         (R : Form (A ×h Γ)),
    Prf
      (⊤ : Form 𝟙)
      (∀h (∃h (∀h (Tm_sub_pr_4_4 ∈ Tm_sub_pr_4_3
                   ⇔
                   R [ ⟨ Tm_sub_pr_4_4 , Tm_sub_pr_4_2 ⟩ ])))).

Notation " Δ ⊢ φ" := (Prf Δ φ) : hol.

Proposition eq_to_Prf
            {B : UU}
            {Γ : Ty B}
            {φ ψ : Form Γ}
            (p : φ = ψ)
  : φ ⊢ ψ.
Proof.
  induction p.
  apply Hyp.
Qed.
