import KSRefinement.RatioReserve

/-!
# Stronger two-cutoff comparison for one transported degree

Use the product bound only after subtracting the two equations.
The inhomogeneous term includes both the change of the source and the
change of the diagonal acting on a bounded family at the second ratio.
The child estimate follows the proof of Hierarchy.comparison.
-/
noncomputable section
namespace KS.Rooted.Hierarchy
open Real Finset Iteration
variable {ι Child L : Type} [Fintype Child] {r : L → ℕ} {μ s C : ℝ}
  (H : Hierarchy ι Child L r μ s C)

theorem comparison_pair {ρ₀ : ℝ} (h : ∃ M : ℝ, 0 ≤ M ∧ ∀ a b m c,
    LiftBound r μ (s^(0+1:ℕ)) (M * ρ₀^m)
      (H.lift a m 0 (fun _ => c) - H.lift b m 0 (fun _ => c))) {J : ℕ} (d : Degree J) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ a b m (v : Coeff L d.k),
      ‖H.D d a m v - H.D d b m v‖ ≤ K * ρ₀^m * ‖v‖ := by
  obtain ⟨M,hM,hD⟩ := h
  have hs := zero_lt_two.trans_le H.grouping
  have hc := H.constant
  have hp := prefactor_nonneg H.decay d.k
  let A := (d.k:ℝ) * (prefactor H.decay d.k * (M * C^(d.k-1)) * (s^(-2:ℝ))^d.k)
  have ha : 0 ≤ A := by unfold A; positivity
  refine ⟨s^((1:ℝ)-d.ell) * (Fintype.card Child : ℝ) * A,by positivity,fun a b m v => ?_⟩
  have hk := lt_of_lt_of_le zero_lt_two d.minDeg
  rw [D_apply,D_apply,← smul_sub,← sum_sub_distrib,norm_smul,
    Real.norm_of_nonneg (rpow_nonneg hs.le _)]
  refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (rpow_nonneg hs.le _)).trans ?_
  refine (mul_le_mul_of_nonneg_left (sum_le_sum (g := fun _ => A * ρ₀^m * ‖v‖) ?_)
    (rpow_nonneg hs.le _)).trans ?_
  · intro c _
    refine (LiftBound.difference (H.estimate a m 0 (fun _ => c))
      (H.estimate b m 0 (fun _ => c)) (hD a b m c) hk v).trans_eq ?_
    unfold A
    simp only [pow_one]
    ring_nf
  rw [sum_const,card_univ,nsmul_eq_mul]
  exact le_of_eq (by ring)

end KS.Rooted.Hierarchy

namespace KS.Block
open Iteration Rooted Real Finset Axial
open Cover (Component)
open scoped Classical
variable {S : Schedule} {p q ν : ℝ} {d : Degree 5} {E : Type} [NormedAddCommGroup E]
  {f g : ℕ → E} {X : ℕ → Jets}

theorem Schedule.Allows.diagonal_rate (h : S.Allows p) (d : Degree 5) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ a b m (v : Space Component d),
      ‖S.G.H.D d a m v - S.G.H.D d b m v‖ ≤ K * ((S.s:ℝ)^(-p))^m * ‖v‖ :=
  S.G.H.comparison_pair h.lift_rate d

theorem Schedule.path (S : Schedule) (i n : ℕ) : S.stage (finer i) n = i+S.k*n := by
  rw [stage,logRatio_finer]

theorem Schedule.path_transport (S : Schedule) (i n : ℕ) (d : Degree 5) (v : Space Component d) :
    S.transport d (i+S.k*n) v = S.G.H.D d (finer i) n v := by
  rw [← S.path,S.transport_at]

theorem MeshRate.bounded (h : MeshRate S p f) : ∃ B : ℝ, 0 ≤ B ∧ ∀ i, ‖f i‖ ≤ B := by
  obtain ⟨K,hk,h⟩ := h
  refine ⟨K+‖f 0‖,by positivity,fun i => ?_⟩
  exact (show ‖f i‖ ≤ ‖f i - f 0‖ + ‖f 0‖ by simpa using norm_add_le (f i - f 0) (f 0)).trans
    (add_le_add (show ‖f i - f 0‖ ≤ K by simpa using h i 0 0) le_rfl)

theorem MeshRate.sub (h : MeshRate S p f) (k : MeshRate S p g) :
    MeshRate S p (fun i => f i - g i) := by
  obtain ⟨B,hb,h⟩ := h
  obtain ⟨C,hc,k⟩ := k
  refine ⟨B+C,add_nonneg hb hc,fun i j n => ?_⟩
  rw [sub_sub_sub_comm,add_mul]
  exact (norm_sub_le ..).trans (add_le_add (h i j n) (k i j n))

theorem MeshRate.zero (S : Schedule) (p : ℝ) : MeshRate S p (fun _ => (0:E)) :=
  ⟨0,le_rfl,fun _ _ _ => by simp⟩

theorem MeshRate.change {k : ℕ} {v : ℕ → Coeff Component k} (h : MeshRate S p v)
    (hp : 0 < ν) (hl : ν ≤ S.μ) :
    MeshRate (S.withWeight hp hl) p (fun i => reweight Cover.radius hl k (v i)) := by
  obtain ⟨K,hk,h⟩ := h
  refine ⟨K,hk,fun i j n => ?_⟩
  rw [← map_sub]
  exact (reweight_norm ..).trans (h i j n)

variable {x F : ℕ → Space Component d}

theorem MeshRate.propagate (h : MeshRate S p F) (ha : S.Allows p)
    (hd : ¬d.Gaussian) (hb : ∃ B : ℝ, 0 ≤ B ∧ ∀ i, ‖x i‖ ≤ B)
    (he : ∀ r, x (r+S.k) = S.transport d r (x r) + F r) :
    MeshRate S p x := by
  obtain ⟨K,hk,hK⟩ := ha.diagonal_rate d
  obtain ⟨B,hb,hB⟩ := hb
  let X (i : ℕ × ℕ) (n : ℕ) := x (i.1+S.k*n) - x (i.2+S.k*n)
  let D (i : ℕ × ℕ) := S.G.H.D d (finer i.1)
  let G (i : ℕ × ℕ) (n : ℕ) :=
    S.G.H.D d (finer i.1) n (x (i.2+S.k*n)) - S.G.H.D d (finer i.2) n (x (i.2+S.k*n))
  let W (i : ℕ × ℕ) (n : ℕ) := F (i.1+S.k*n) - F (i.2+S.k*n)
  have hp : p < 1 := ha.small.trans (by norm_num)
  have hd' : ProductEstimate S.s d D := by
    obtain ⟨C,hc,hC⟩ := S.G.diagonal_products d
    exact ⟨C,hc,fun i => hC (finer i.1)⟩
  have hi : ∃ A : ℝ, 0 ≤ A ∧ ∀ i, ‖X i 0‖ ≤ A :=
    ⟨_,add_nonneg hb hb,fun i => (norm_sub_le ..).trans (add_le_add (hB _) (hB _))⟩
  have ht : ∀ i n, X i (n+1) = D i n (X i n) + (G i n + W i n) := by
    intro i n
    simp only [X,D,G,W,Nat.mul_succ,← add_assoc,he,S.path_transport,map_sub]
    abel
  have hg : UniformRate ((S.s:ℝ)^(-p)) G := by
    refine ⟨K*B,by positivity,fun i n => ?_⟩
    rw [mul_right_comm K B]
    exact (hK _ _ _ _).trans (mul_le_mul_of_nonneg_left (hB _) (by positivity))
  have hw : UniformRate ((S.s:ℝ)^(-p)) W := by
    obtain ⟨A,hA,hF⟩ := h
    exact ⟨A,hA,fun i => hF i.1 i.2⟩
  obtain ⟨A,hA,hX⟩ := uniform_step S.large hp hd hd' hi ht (hg.add hw)
  exact ⟨A,hA,fun i j => hX (i,j)⟩

end KS.Block
