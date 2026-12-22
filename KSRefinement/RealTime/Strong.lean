import KSRefinement.RealTime.System

/-!
# Strong continuity of real time evolution and continuity in all time arguments
-/
noncomputable section
namespace KS.RealTime
open Filter Topology
open scoped InnerProductSpace

variable {X : Type} [TopologicalSpace X] {E ι : Type}
  [NormedAddCommGroup E] [InnerProductSpace ℂ E]

namespace Diagonal
variable (L : Diagonal E ι)

theorem U_continuous (x : E) : Continuous (fun t => L.U t x) := by
  let s (u : Finset ι) := ∑ i ∈ u, L.b.repr x i • L.b i
  have hs : Tendsto s atTop (𝓝 x) := L.b.hasSum_repr x
  have ht : TendstoUniformly (fun u t => L.U t (s u)) (fun t => L.U t x) atTop := by
    refine Metric.tendstoUniformly_iff.mpr fun ε hε => ?_
    filter_upwards [Metric.tendsto_nhds.mp hs ε hε] with u hu t
    rw [dist_eq_norm,← map_sub]
    exact (L.U_le _ _).trans_lt (by rwa [← dist_eq_norm,dist_comm])
  refine ht.continuous (Eventually.of_forall fun u => ?_).frequently
  simp only [s,map_sum,map_smul,L.U_basis]
  refine continuous_finsetSum _ fun i _ => ?_
  unfold phase imaginary
  fun_prop

theorem continuous_U {t : X → ℝ} {v : X → E} (ht : Continuous t) (hv : Continuous v) :
    Continuous (fun x => L.U (t x) (v x)) := by
  refine continuous_iff_continuousAt.mpr fun x => ?_
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have hs := ((L.U_continuous (v x)).comp ht).continuousAt (x := x)
  have h := (tendsto_iff_norm_sub_tendsto_zero.mp (hv.continuousAt (x := x))).add
    (tendsto_iff_norm_sub_tendsto_zero.mp hs)
  rw [add_zero] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ => norm_nonneg _)
    fun y => ?_
  have hle := L.U_le (t y) (v y - v x)
  rw [map_sub] at hle
  exact (norm_sub_le_norm_sub_add_norm_sub _ (L.U (t y) (v x)) _).trans (add_le_add hle le_rfl)

end Diagonal

variable {α : Type}

theorem System.correlation_unit (S : System α) (h₀ : S.correlation [] = 1)
    (l : List (α × ℝ)) : ‖S.correlation l‖ ≤ 1 := by
  have hΩ : ‖S.Ω‖ * ‖S.Ω‖ = 1 := by
    have he : ⟪S.Ω,S.Ω⟫_ℂ = 1 := h₀
    have hn := congrArg norm he
    rwa [inner_self_eq_norm_sq_to_K,norm_pow,RCLike.norm_ofReal,
      abs_of_nonneg (norm_nonneg _),sq,norm_one] at hn
  have hprod (l : List (α × ℝ)) : ‖S.product l S.Ω‖ ≤ ‖S.Ω‖ := by
    induction l with
    | nil => exact le_rfl
    | cons a l ih =>
      simp only [product,List.map_cons,List.prod_cons,timed,S.apply_mul]
      exact (S.L.U_le _ _).trans ((S.contract _ _).trans ((S.L.U_le _ _).trans ih))
  exact (norm_inner_le_norm S.Ω (S.product l S.Ω)).trans
    ((mul_le_mul_of_nonneg_left (hprod _) (norm_nonneg _)).trans hΩ.le)

theorem System.continuous_product (S : System α) (l : List α) {t : X → α → ℝ}
    (ht : ∀ a, Continuous (fun x => t x a)) :
    Continuous fun x => S.product (l.map fun a => (a,t x a)) S.Ω := by
  induction l with
  | nil => exact continuous_const
  | cons a l ih =>
    simp only [List.map_cons,System.product,List.prod_cons,S.apply_mul,System.timed]
    exact S.L.continuous_U (ht a).neg ((S.A a).continuous.comp (S.L.continuous_U (ht a) ih))

/-- List order is fixed, with one independently variable real time per index. -/
def orderedList {m : ℕ} (t : Fin m → ℝ) := (List.finRange m).map fun i => (i,t i)

@[simp] theorem orderedList_length {m : ℕ} (t : Fin m → ℝ) : (orderedList t).length = m := by
  simp [orderedList]

theorem orderedList_window {m : ℕ} {t : Fin m → ℝ} {H : ℝ} (h : ∀ i, |t i| ≤ H) :
    InWindow H (orderedList t) := by
  rintro p hp
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hp
  exact h i

theorem System.continuous_correlation {m : ℕ} (S : System (Fin m)) :
    Continuous (fun t => S.correlation (orderedList t)) :=
  continuous_const.inner (S.continuous_product (List.finRange m) (t := id) continuous_apply)

end KS.RealTime
