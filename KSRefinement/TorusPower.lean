import KSRefinement.FlatSystem
import KSRefinement.QuadraticCoercivity

/-!
# Curl domination for the periodic real Gaussian assignment

Every ordered pair of directions is stored in the matrix. The three
orientations used by the Gaussian estimate each occur twice.
-/
noncomputable section
namespace KS.Flat
open Cover Finset
open Grid (Point site project project_add project_site)
open SlabTime (Short first second assigned assigned_move extraction directCost price)

variable {N T m : ℕ} {c : ℝ} {A : Cochain}

theorem ordered_curl (A : Cochain) (z : Site) :
    ∑ i : Fin 3, ∑ j : Fin 3, curl A (z,i,j)^2 =
      2 * ∑ i : Fin 3, curl A (z,first i,second i)^2 := by
  simp only [Fin.sum_univ_three,show first 0 = 1 from rfl,show first 1 = 0 from rfl,
    show first 2 = 0 from rfl,show second 0 = 2 from rfl,show second 1 = 1 from rfl,
    show second 2 = 2 from rfl,curl]
  ring

theorem assigned_periodic (hc : Short c) (hm : 0 < m) (ha : Periodic N T A)
    {x y : Site} (he : project N T x = project N T y) :
    assigned m c x A = assigned m c y A := by
  have h : A ∘ shift x = A ∘ shift y := by
    funext e
    rcases e with ⟨z,i⟩
    exact ha (x+z) (y+z) (by rw [project_add,he,project_add]) i
  rw [assigned_move hc hm x,assigned_move hc hm y,h]

variable [NeZero N] [NeZero T]

theorem Periodic.bounded (ha : Periodic N T A) : Slab.boundedField A := by
  let v := readGrid N T A
  refine ⟨‖v‖,norm_nonneg _,?_⟩
  rintro ⟨x,i⟩
  rw [← ha.sample x i,← Real.norm_eq_abs]
  exact norm_le_pi_norm v (project N T x,i)

def power (N T : ℕ) [NeZero N] [NeZero T] (m : ℕ) (c : ℝ) (A : Cochain) :=
  ∑ z : Point N T, assigned m c (site z) A

theorem power_translate (hc : Short c) (hm : 0 < m) (ha : Periodic N T A) (v : Site) :
    (∑ z : Point N T, assigned m c (site z+v) A) = power N T m c A := by
  let f := fun z : Point N T => assigned m c (site z) A
  refine Eq.trans ?_ (Equiv.sum_comp (Equiv.addRight (project N T v)) f)
  refine sum_congr rfl fun z _ => assigned_periodic hc hm ha ?_
  rw [project_add,project_site,project_site]
  rfl

theorem curl_total (hc : Short c) (hm : 0 < m) (ha : Periodic N T A) :
    energy N T (curl A) ≤ 2*directCost c * power N T m c A := by
  have he (z : Point N T) :
      ∑ i : Fin 3, ∑ j : Fin 3, curl A (site z,i,j)^2 ≤
        2 * (3 * (54 * price c * ∑ v ∈ Block.near, assigned m c (site z+v) A)) := by
    rw [ordered_curl]
    refine mul_le_mul_of_nonneg_left ?_ zero_le_two
    refine (sum_le_sum (s := univ) (fun i _ => extraction hc hm ha.bounded (site z) i)).trans_eq ?_
    rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    norm_num
  rw [energy,Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type (α₁ := Fin 3)]
  refine (sum_le_sum (s := univ) (fun z _ => he z)).trans_eq ?_
  rw [← mul_sum,← mul_sum,← mul_sum,sum_comm]
  simp only [power_translate hc hm ha,sum_const,nsmul_eq_mul,directCost]
  ring

theorem power_lower (hc : Short c) (hm : 0 < m) (ha : Periodic N T A) :
    SlabTime.coerciveRate c * energy N T (curl A) ≤ power N T m c A :=
  (inv_mul_le_iff₀ (mul_pos zero_lt_two (SlabTime.directCost_pos hc.1))).mpr (curl_total hc hm ha)

end KS.Flat
