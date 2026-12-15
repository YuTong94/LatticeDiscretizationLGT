import KSRefinement.SlabExpansion

/-!
# Extensive coefficient estimates from individual link derivatives
-/
noncomputable section
namespace KS.Microscopic
open Wilson Energy Real MeasureTheory Function Filter Topology Finset Cube Set Metric
open Hamiltonian Hamiltonian.Poly
open scoped Classical ENNReal NNReal
set_option synthInstance.maxSize 2048
variable {N : ℕ} [NeZero N] {G a c t r d R C : ℝ}

variable {f g : Config N → ℝ} {e : Link N} {j : Fin 3}

variable {h s δ b K D : ℝ} {J : ℕ} {E : Config N → ℝ} {u : ℕ → Config N → ℝ}

namespace WKB
variable {W V U : Config N}

variable {dE : Config N → ℝ} {du : ℕ → Config N → ℝ}

def loss (D : ℝ) := 3 * (D + D^2)

theorem loss_nonneg (hd : 0 ≤ D) : 0 ≤ loss D := by unfold loss; positivity

structure Pointwise (E : Config N → ℝ) (u : ℕ → Config N → ℝ)
    (W : Config N) (J : ℕ) (D s : ℝ) : Prop where
  phase : ∀ e j, |diff e j E W| ≤ D/s
  first : ∀ i ≤ J, ∀ e j, |diff e j (u i) W| ≤ D * s^i
  second : ∀ e j, |diff e j (diff e j (u J)) W| ≤ D * s^J

theorem count {F : Link N → Fin 3 → ℝ} (h : ∀ e j, |F e j| ≤ D) :
    |∑ e, ∑ j, F e j| ≤ 3 * (Micro.edges N:ℝ) * D := by
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (g := fun _ : Link N =>
    ∑ _ : Fin 3, D) ?_).trans_eq ?_)
  · exact fun e _ => (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => h e j)
  simp [Micro.edges]
  ring

theorem Pointwise.localBounds (L : Pointwise E u W J D s) (hd : 0 ≤ D) (hs : 0 < s)
    (dE : Config N → ℝ) (du : ℕ → Config N → ℝ) :
    Slab.LocalBounds (dataAt W E dE u du) J (Micro.edges N) (loss D) s := by
  have hm : 0 ≤ (Micro.edges N:ℝ) := Nat.cast_nonneg _
  constructor
  · refine (count L.second).trans ?_
    have he : D ≤ D+D^2 := le_add_of_nonneg_right (sq_nonneg _)
    unfold loss
    rw [show 3*(Micro.edges N:ℝ)*(D*s^J) = 3*D*Micro.edges N*s^J by ring]
    gcongr
  intro i hi k hk
  have hb (e : Link N) (j : Fin 3) :
      |diff e j (u i) W * diff e j (u k) W| ≤ D^2 * s^(i+k) := by
    rw [abs_mul]
    refine (mul_le_mul (L.first i hi e j) (L.first k hk e j)
      (abs_nonneg _) (by positivity)).trans_eq ?_
    rw [pow_add]
    ring
  refine (count hb).trans ?_
  unfold loss
  rw [show 3*(Micro.edges N:ℝ)*(D^2*s^(i+k)) = 3*D^2*Micro.edges N*s^(i+k) by ring]
  have he : D^2 ≤ D+D^2 := le_add_of_nonneg_left hd
  gcongr

theorem scaled {x : ℝ} {i : ℕ} (hd : 0 ≤ D) (hh : 0 < h) (hs : 0 < s) (hz : h*s ≤ 1)
    (hx : |x| ≤ D * s^i) : |h^i * x| ≤ D := by
  rw [abs_mul,abs_of_nonneg (pow_nonneg hh.le _)]
  refine (mul_le_mul_of_nonneg_left hx (by positivity : 0 ≤ h^i)).trans ?_
  rw [mul_left_comm,← mul_pow]
  exact mul_le_of_le_one_right hd (pow_le_one₀ (mul_pos hh hs).le hz)

theorem sum_bound {F : ℕ → ℝ} (hd : 0 ≤ D) (hh : 0 < h) (hs : 0 < s) (hz : h*s ≤ 1)
    (hx : ∀ i ≤ J, |F i| ≤ D * s^i) :
    |∑ i ∈ range (J+1), h^i * F i| ≤ ((J:ℝ)+1)*D := by
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (g := fun _ => D) fun i hi =>
    scaled hd hh hs hz (hx i (Nat.le_of_lt_succ (mem_range.mp hi)))).trans_eq ?_)
  simp

omit [NeZero N] in
theorem Pointwise.gradient (L : Pointwise E u W J D s) (hE : Regular E)
    (hu : ∀ i ≤ J, Regular (u i))
    (hd : 0 ≤ D) (hh : 0 < h) (hs : 0 < s) (hz : h*s ≤ 1)
    (c : ℝ) (e : Link N) (j : Fin 3) :
    |diff e j (series J h c E u) W| ≤ (((J:ℝ)+2)*D)/(h*s) := by
  rw [first_series hE hu]
  refine (abs_add_le ..).trans ((add_le_add (b := h⁻¹ * (D/s)) ?_ (sum_bound
    (F := fun i => diff e j (u i) W) hd hh hs hz (fun i hi => L.first i hi e j))).trans ?_)
  · rw [abs_mul,abs_neg,abs_inv,abs_of_pos hh]
    exact mul_le_mul_of_nonneg_left (L.phase e j) (by positivity)
  rw [le_div_iff₀ (mul_pos hh hs),add_mul,
    show h⁻¹ * (D/s) * (h*s) = D by field_simp]
  exact (add_le_add le_rfl (mul_le_of_le_one_right (by positivity) hz)).trans_eq (by ring)

end WKB
end KS.Microscopic
