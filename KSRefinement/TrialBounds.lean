import KSRefinement.SectorMoment

/-!
# The full retained action on the regular region

After multiplying by the local coupling t, each term apart from
the Gaussian degree has a factor at most max(t,δ). This also includes
the quadratic terms of positive loop order.
-/

noncomputable section
namespace KS.Trial
open Iteration Finset
open Block (Jets)
open scoped Classical

local instance : Fintype (Degree 5) := Fintype.ofFinite _

def principal : Degree 5 := ⟨0,2,le_rfl,by decide⟩

theorem principal_gaussian : principal.Gaussian := ⟨rfl,rfl⟩

theorem principal_of_gaussian (d : Degree 5) (h : d.Gaussian) : d = principal := by
  rcases d with ⟨e,k,_,_⟩
  obtain ⟨rfl,rfl⟩ : e = 0 ∧ k = 2 := h
  rfl

variable {μ δ t B : ℝ} {N T : ℕ} [NeZero N] [NeZero T]
    {v : Jets} {U : SpaceTime N T}

def piece (μ t : ℝ) (U : SpaceTime N T) (v : Jets) (d : Degree 5) :=
  t^d.ell * sector μ (v d) U

theorem scaled (ht : 0 < t) (μ : ℝ) (U : SpaceTime N T) (v : Jets) :
    t * action μ t U v = ∑ d : Degree 5, piece μ t U v d := by
  unfold action root
  rw [sum_comm,mul_sum]
  refine sum_congr rfl fun d _ => ?_
  rw [← mul_sum,← mul_assoc,factor,mul_div_cancel₀ _ ht.ne']
  rfl

def price (hm : 0 < μ) (B : ℝ) (d : Degree 5) := sectorCost hm d.k * B

theorem price_nonneg (hm : 0 < μ) (hb : 0 ≤ B) (d : Degree 5) : 0 ≤ price hm B d :=
  mul_nonneg (sectorCost_nonneg _ _) hb

def totalPrice (hm : 0 < μ) (B : ℝ) := ∑ d : Degree 5, price hm B d

theorem totalPrice_nonneg (hm : 0 < μ) (hb : 0 ≤ B) : 0 ≤ totalPrice hm B :=
  sum_nonneg fun d _ => price_nonneg hm hb d

theorem piece_bound (hm : 0 < μ) (ht : 0 < t) (hn : 0 ≤ δ)
    (h : Axial.Regular δ (Grid.lift U)) (hv : ∀ d, ‖v d‖ ≤ B) (d : Degree 5)
    {a : ℝ} (ha : t^d.ell * δ^(d.k-2) ≤ a) :
    |piece μ t U v d| ≤ price hm B d * a * Grid.W U := by
  have hb := (norm_nonneg _).trans (hv d)
  have hp := sectorCost_nonneg hm d.k
  have hw := Grid.W_nonneg U
  rw [piece,abs_mul,abs_of_pos (pow_pos ht _)]
  refine (mul_le_mul_of_nonneg_left (sector_bound hm (v d) d.minDeg hn h)
    (by positivity : 0 ≤ t^d.ell)).trans ?_
  refine le_trans (b := sectorCost hm d.k * ‖v d‖ * (t^d.ell * δ^(d.k-2)) *
    Grid.W U) (le_of_eq (by ring)) ?_
  exact mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul_of_nonneg_left (hv d) hp)
    ha (by positivity) (price_nonneg hm hb d)) hw

theorem action_upper (hm : 0 < μ) (ht : 0 < t) (ht' : t ≤ 1) (hn : 0 ≤ δ)
    (hd : δ ≤ 1) (h : Axial.Regular δ (Grid.lift U)) (hv : ∀ d, ‖v d‖ ≤ B) :
    |t * action μ t U v| ≤ totalPrice hm B * Grid.W U := by
  rw [scaled ht,totalPrice,sum_mul]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun d _ => ?_)
  have ha : t^d.ell * δ^(d.k-2) ≤ 1 :=
    (mul_le_of_le_one_left (by positivity) (pow_le_one₀ ht.le ht')).trans (pow_le_one₀ hn hd)
  simpa only [mul_one] using piece_bound hm ht hn h hv d ha

theorem extra (ht : 0 < t) (hd : t ≤ δ) (hd' : δ ≤ 1)
    {d : Degree 5} (he : d ≠ principal) : t^d.ell * δ^(d.k-2) ≤ δ := by
  have hn := ht.le.trans hd
  by_cases h : d.ell = 0
  · have hm : d.k - 2 ≠ 0 := by
      have := d.minDeg
      exact fun hz => he (principal_of_gaussian d ⟨h,by omega⟩)
    rw [h,pow_zero,one_mul]
    exact pow_le_of_le_one hn hd' hm
  exact (mul_le_of_le_one_right (by positivity) (pow_le_one₀ hn hd')).trans
    ((pow_le_of_le_one ht.le (hd.trans hd') h).trans hd)

theorem remainder_bound (hm : 0 < μ) (ht : 0 < t) (hd : t ≤ δ) (hd' : δ ≤ 1)
    (h : Axial.Regular δ (Grid.lift U)) (hv : ∀ d, ‖v d‖ ≤ B) :
    |t * action μ t U v - sector μ (v principal) U| ≤ totalPrice hm B * δ * Grid.W U := by
  have hn := ht.le.trans hd
  have hb := (norm_nonneg _).trans (hv principal)
  have hw := Grid.W_nonneg U
  have hp : piece μ t U v principal = sector μ (v principal) U :=
    by rw [piece,principal_gaussian.1,pow_zero,one_mul]
  rw [scaled ht,← add_sum_erase _ _ (mem_univ principal),hp,add_sub_cancel_left,
    totalPrice,sum_mul,sum_mul]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun d he =>
    piece_bound hm ht hn h hv d (extra ht hd hd' (mem_erase.mp he).1)).trans ?_)
  exact sum_le_sum_of_subset_of_nonneg (erase_subset _ _) fun d _ _ =>
    mul_nonneg (mul_nonneg (price_nonneg _ hb d) hn) hw

end KS.Trial
