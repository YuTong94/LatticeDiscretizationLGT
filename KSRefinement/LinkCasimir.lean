import KSRefinement.LinkDerivative

/-!
# The link Casimir on products of coordinates

The sum of the three derivative pairings is the Euclidean contraction
minus the radial contribution, divided by four. This identity determines
both the lower-degree terms in the Casimir and its rotation covariance.
-/

noncomputable section
namespace KS.Hamiltonian.Poly
open Wilson Energy
open scoped RealInnerProductSpace

variable {N : ℕ} {f g : Wave N} {m n : ℕ}

theorem casimir_eq (e : Link N) (f : Wave N) :
    casimir e f = -∑ j : Fin 3, D e j (D e j f) := by
  funext U
  simp [casimir]

theorem casimir_mem (hf : f ∈ space N m) (e : Link N) : casimir e f ∈ space N m := by
  rw [casimir_eq]
  exact (space N m).neg_mem ((space N m).sum_mem fun j _ => D_mem (D_mem hf _ _) e j)

theorem casimir_add (hf : f ∈ space N m) (hg : g ∈ space N n) (e : Link N) :
    casimir e (f+g) = casimir e f + casimir e g := by
  simp only [casimir_eq,(diff hf).add_rule (diff hg),
    (diff (D_mem hf e _)).add_rule (diff (D_mem hg e _)),Finset.sum_add_distrib,neg_add]

theorem casimir_smul (hf : f ∈ space N m) (a : ℂ) (e : Link N) :
    casimir e (a • f) = a • casimir e f := by
  simp only [casimir_eq,(diff hf).scale, (diff (D_mem hf e _)).scale, Finset.smul_sum,smul_neg]

theorem casimir_const (e : Link N) (a : ℂ) : casimir e (fun _ => a) = 0 := by
  have hz (j : Fin 3) : D e j 0 = 0 := D_const 0 _ _
  simp [casimir_eq,D_const,hz]

theorem casimir_X (e : Link N) (l : Letter N) :
    casimir e (X l) = if l.1 = e then (3/4 : ℂ) • X l else 0 := by
  rcases l with ⟨k,v⟩
  by_cases hk : k = e
  · subst k
    rw [ite_eq_left rfl]
    funext U
    exact casimir_coeff e (Complex.ofRealCLM.comp (innerSL ℝ v)) U
  · have hz (j : Fin 3) : D e j 0 = 0 := D_const 0 _ _
    simp [casimir_eq,D_X,hk,hz]

def pair (e : Link N) (f g : Wave N) : Wave N :=
  ∑ j : Fin 3, D e j f * D e j g

theorem casimir_mul (hf : f ∈ space N m) (hg : g ∈ space N n) (e : Link N) :
    casimir e (f*g) = casimir e f * g + f * casimir e g - (2 : ℂ) • pair e f g := by
  have h (j : Fin 3) : D e j (D e j (f*g)) =
      D e j (D e j f) * g + f * D e j (D e j g) + (2 : ℂ) • (D e j f * D e j g) := by
    rw [(diff hf).product (diff hg),
      ((diff (D_mem hf e j)).mul (diff hg)).add_rule ((diff hf).mul (diff (D_mem hg e j))),
      (diff (D_mem hf e j)).product (diff hg), (diff hf).product (diff (D_mem hg e j))]
    rw [two_smul]
    abel
  simp only [casimir_eq,h,Finset.sum_add_distrib,← Finset.sum_mul,← Finset.mul_sum,
    ← Finset.smul_sum,neg_mul,mul_neg,pair]
  abel

theorem pair_mul (e : Link N) (f : Wave N) {g k : Wave N} (hg : Diff g) (hk : Diff k) :
    pair e f (g*k) = pair e f g * k + g * pair e f k := by
  simp only [pair,hg.product hk,Finset.sum_mul,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  ring

private theorem proj_pair (v w : Q) (q : SU2) :
    ∑ j : Fin 3, ⟪v,spin j * (q : Q)⟫ * ⟪w,spin j * (q : Q)⟫ =
      (⟪v,w⟫ - ⟪v,(q : Q)⟫ * ⟪w,(q : Q)⟫) / 4 := by
  have h (a b : Q) :
      ∑ j : Fin 3, ⟪a,spin j⟫ * ⟪b,spin j⟫ = (⟪a,b⟫ - a.re * b.re) / 4 := by
    simp [Fin.sum_univ_succ,spin,axisQ,Quaternion.inner_def]
    ring
  have hr (a b : Q) : ⟪a,b*(q : Q)⟫ = ⟪a * star (q : Q),b⟫ := by
    rw [Quaternion.inner_def,Quaternion.inner_def,star_mul,mul_assoc]
  have hi : ⟪v * star (q : Q),w * star (q : Q)⟫ = ⟪v,w⟫ := by
    rw [Quaternion.inner_def,Quaternion.inner_def,star_mul,star_star,← mul_assoc,
      mul_assoc v,Unitary.star_mul_self_of_mem q.property,mul_one]
  simp only [hr,h,hi]
  rfl

theorem pair_X (e : Link N) (l k : Letter N) :
    pair e (X l) (X k) =
      if l.1 = e ∧ k.1 = e then
        (1/4 : ℂ) • ((fun _ => (⟪l.2,k.2⟫ : ℂ)) - X l * X k) else 0 := by
  rcases l with ⟨a,v⟩
  rcases k with ⟨b,w⟩
  by_cases ha : a = e
  · subst a
    by_cases hb : b = e
    · subst b
      funext U
      have h := congrArg Complex.ofReal (proj_pair v w (U e.1 e.2))
      push_cast at h
      simp only [pair,Finset.sum_apply,Pi.mul_apply,D_X,ite_true,X,← spin_pair,
        Pi.smul_apply,Pi.sub_apply,smul_eq_mul, and_self]
      rw [h]
      ring
    · simp [pair,D_X,hb]
  · simp [pair,D_X,ha]

theorem pair_mon_rotate (e : Link N) (L R : Config N) (l : Letter N) (w : Word N) :
    pair e (X (twisted L R l)) (mon (w.map (twisted L R))) =
      pair e (X l) (mon w) ∘ rotate L R := by
  induction w with
  | nil =>
    have hz (j : Fin 3) : D e j 1 = 0 := D_const 1 _ _
    simp [mon,pair,hz,Function.comp_def]
    rfl
  | cons k w ih =>
    have pp : pair e (X (twisted L R l)) (X (twisted L R k)) =
        pair e (X l) (X k) ∘ rotate L R := by
      rw [pair_X,pair_X]
      by_cases he : l.1 = e ∧ k.1 = e
      · have h1 : (twisted L R l).1 = e := he.1
        have h2 : (twisted L R k).1 = e := he.2
        rw [ite_eq_left ⟨h1,h2⟩,ite_eq_left he,X_twist,X_twist]
        have h : ⟪(twisted L R l).2,(twisted L R k).2⟫ = ⟪l.2,k.2⟫ := by
          simp only [twisted,he.1,he.2,twist_inner]
        rw [h]
        rfl
      · exact (ite_eq_right he).trans (by rw [ite_eq_right he]; rfl)
    rw [List.map_cons,mon,mon,pair_mul e _ (diff_X _) (diff_mon _),
      pair_mul e (X l) (diff_X k) (diff_mon w),pp,ih,mon_twist,X_twist]
    rfl

theorem casimir_rotate (e : Link N) (L R : Config N) (w : Word N) :
    casimir e (mon (w.map (twisted L R))) = casimir e (mon w) ∘ rotate L R := by
  induction w with
  | nil =>
    have hz : casimir e 1 = 0 := casimir_const e 1
    simp [mon,hz,Function.comp_def]
    rfl
  | cons l w ih =>
    have h : casimir e (X (twisted L R l)) = casimir e (X l) ∘ rotate L R := by
      rw [casimir_X,casimir_X,X_twist]
      change (if l.1 = e then _ else _) = _
      split <;> rfl
    rw [List.map_cons,mon,mon,casimir_mul (X_mem _) (mon_mem le_rfl),
      casimir_mul (X_mem l) (mon_mem le_rfl),ih,h,pair_mon_rotate,X_twist,mon_twist]
    rfl

end KS.Hamiltonian.Poly
