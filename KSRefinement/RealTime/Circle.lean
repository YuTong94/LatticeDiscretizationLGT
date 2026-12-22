import KSRefinement.RealTime.Arc

/-!
# Cutting the periodic path integral at opposite vertices
-/
noncomputable section
namespace KS.RealTime.Arc
open MeasureTheory Function Finset

variable {α X I : Type} [MeasurableSpace X] {μ : Measure X} {K : X → X → ℝ}
  {f : α → X → ℝ} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  [SecondCountableTopology X] [BorelSpace X] [IsProbabilityMeasure μ]
  [Group X] [MeasurableMul₂ X] [μ.IsMulLeftInvariant] [μ.IsMulRightInvariant]
  [Fintype I] [DecidableEq I]

theorem integrate_pair {i j : I} (h : i ≠ j) {G : X → X → ℝ} (hg : Continuous (uncurry G)) :
    (∫ x, G (x i) (x j) ∂Measure.pi fun _ : I => μ) =
      ∫ u, ∫ v, G u v ∂μ ∂μ := by
  have hr (F : (I → X) → ℝ) (hc : Continuous F) (k : I) :=
    Kernel.resample (μ := μ) k F hc.measurable (by
      obtain ⟨C,hC⟩ := isCompact_univ.exists_bound_of_continuousOn hc.continuousOn
      exact ⟨C,fun x => hC x (Set.mem_univ _)⟩)
  rw [hr _ (edge_cont hg i j) j]
  simp only [update_self,update_of_ne h]
  have hc : Continuous (fun u => ∫ v, G u v ∂μ) := by
    simpa only [Measure.restrict_univ] using!
      continuous_parametric_integral_of_continuous (μ := μ) hg isCompact_univ
  rw [hr _ (show Continuous (fun x : I → X => ∫ v, G (x i) v ∂μ) from
    hc.comp (continuous_apply i)) i]
  simp

theorem two_arcs (hk : Continuous (uncurry K)) (hf : ∀ a, Continuous (f a))
    (p q : Code α) (e d : ℕ → I)
    (he : Set.InjOn e (Set.Iic (edges p))) (hd : Set.InjOn d (Set.Iic (edges q)))
    (h₀ : d 0 = e 0) (h₁ : d (edges q) = e (edges p))
    (hsep : ∀ i, 0 < i → i < edges p → ∀ j ≤ edges q, d j ≠ e i) :
    (∫ x, eval K f p e x * eval K f q d x ∂Measure.pi fun _ : I => μ) =
      ∫ u, ∫ v, kernel μ K f p u v * kernel μ K f q u v ∂μ ∂μ := by
  have hq : Outside (eval K f q d) e (edges p) := by
    intro i hi hi' x y
    exact congr q d (fun j hj => update_of_ne (hsep i hi hi' j hj) _ _)
  rw [collapse hk hf p e (eval_cont hk hf q d) hq
    (fun i _ hi j hj h => he hj hi.le h)]
  let g := fun x : I → X => kernel μ K f p (x (e 0)) (x (e (edges p)))
  have hg : Continuous g := edge_cont (kernel_cont hk hf p) _ _
  have ho : Outside g d (edges q) := by
    intro i hi hi' x y
    have ha : e 0 ≠ d i := h₀ ▸ (fun h => hi.ne (hd (Nat.zero_le _) hi'.le h) : d 0 ≠ d i)
    have hb : e (edges p) ≠ d i :=
      h₁ ▸ (fun h => hi'.ne' (hd (Set.mem_Iic.mpr le_rfl) hi'.le h) : d (edges q) ≠ d i)
    simp only [g,update_of_ne ha,update_of_ne hb]
  have hij : e 0 ≠ e (edges p) := fun h =>
    (positive p).ne (he (Nat.zero_le _) (Set.mem_Iic.mpr le_rfl) h)
  refine Eq.trans ?_ ((collapse (μ := μ) hk hf q d hg ho
    (fun i _ hi j hj h => hd hj hi.le h)).trans ?_)
  · exact integral_congr_ae (ae_of_all _ fun _ => mul_comm _ _)
  rw [h₀,h₁]
  refine Eq.trans ?_ (integrate_pair (μ := μ) hij
    (G := fun u v => kernel μ K f p u v * kernel μ K f q u v)
    ((kernel_cont hk hf p).mul (kernel_cont hk hf q)))
  exact integral_congr_ae (ae_of_all _ fun _ => mul_comm _ _)

variable {T n : ℕ} [NeZero T]

def plus (T : ℕ) (j : ℕ) : ZMod T := j
def minus (T : ℕ) (j : ℕ) : ZMod T := -(j : ZMod T)

omit [NeZero T] in
theorem meet (ht : T = n+n) : minus T n = plus T n := by
  apply neg_eq_iff_add_eq_zero.mpr
  rw [plus,← Nat.cast_add,← ht,ZMod.natCast_self]

theorem plus_inj (ht : T = n+n) : Set.InjOn (plus T) (Set.Iic n) := by
  have := NeZero.pos T
  intro i hi j hj he
  change i ≤ n at hi
  change j ≤ n at hj
  simpa only [plus,ZMod.val_natCast_of_lt (show i < T by omega),
    ZMod.val_natCast_of_lt (show j < T by omega)] using congrArg ZMod.val he

theorem circle (hk : Continuous (uncurry K)) (hf : ∀ a, Continuous (f a))
    (p q : Code α) (ht : T = n+n) (hp : edges p = n) (hq : edges q = n) :
    (∫ x, eval K f p (minus T) x * eval K f q (plus T) x ∂Measure.pi fun _ : ZMod T => μ) =
      ∫ u, ∫ v, kernel μ K f p u v * kernel μ K f q u v ∂μ ∂μ := by
  apply two_arcs hk hf p q (minus T) (plus T)
  · rw [hp]
    exact fun _ ha _ hb h => plus_inj ht ha hb (neg_injective h)
  · rw [hq]; exact plus_inj ht
  · simp [minus,plus]
  · rw [hp,hq,meet ht]
  rw [hp,hq]
  intro i hi hi' j hj h
  have he : ((j+i:ℕ) : ZMod T) = 0 := by
    rw [Nat.cast_add]
    exact eq_neg_iff_add_eq_zero.mp h
  have hval := congrArg ZMod.val he
  rw [ZMod.val_natCast_of_lt (show j+i < T by omega),ZMod.val_zero] at hval
  omega

def line (K : X → X → ℝ) (n : ℕ) (e : ℕ → I) (x : I → X) :=
  ∏ j ∈ range n, K (x (e j)) (x (e (j+1)))

omit [MeasurableSpace X] [TopologicalSpace X] [CompactSpace X] [T2Space X]
  [SecondCountableTopology X] [BorelSpace X] [Group X] [MeasurableMul₂ X] [Fintype I]
  [DecidableEq I] in
theorem line_succ (K : X → X → ℝ) (n : ℕ) (e : ℕ → I) (x : I → X) :
    line K (n+1) e x = K (x (e 0)) (x (e 1)) * line K n (next e) x := by
  rw [line,prod_range_succ',mul_comm]
  rfl

omit [MeasurableSpace X] [TopologicalSpace X] [CompactSpace X] [T2Space X]
  [SecondCountableTopology X] [BorelSpace X] [Group X] [MeasurableMul₂ X] in
theorem line_plus (x : ZMod T → X) :
    line K T (plus T) x = ∏ j : ZMod T, K (x j) (x (j+1)) := by
  simp only [line,plus,Nat.cast_add_one]
  refine prod_bij (fun i _ => (i : ZMod T)) (fun _ _ => mem_univ _) ?_ ?_ (fun _ _ => rfl)
  · intro a ha b hb h
    simpa only [ZMod.val_natCast_of_lt (mem_range.mp ha), ZMod.val_natCast_of_lt
      (mem_range.mp hb)] using congrArg ZMod.val h
  exact fun j _ => ⟨j.val, mem_range.mpr j.val_lt, ZMod.natCast_zmod_val j⟩

omit [MeasurableSpace X] [TopologicalSpace X] [CompactSpace X] [T2Space X]
  [SecondCountableTopology X] [BorelSpace X] [Group X] [MeasurableMul₂ X] in
theorem line_cycle (ht : T = n+n) (hs : ∀ u v, K u v = K v u) (x : ZMod T → X) :
    line K n (minus T) x * line K n (plus T) x =
      ∏ j : ZMod T, K (x j) (x (j+1)) := by
  let F := fun i : ℕ => K (x i) (x (↑i+1))
  have hT : ∏ i ∈ range T, F i = ∏ j : ZMod T, K (x j) (x (j+1)) := by
    simpa only [F,line,plus,Nat.cast_add_one] using line_plus (K := K) x
  rw [← hT,show range T = range (n+n) by rw [← ht],prod_range_add,mul_comm]
  congr 1
  · simp only [line,plus,F,Nat.cast_add_one]
  rw [line,← prod_range_reflect (fun i => F (n+i)) n]
  apply prod_congr rfl
  intro i hi
  have h : n + (n - 1 - i) + (i+1) = T := by have := mem_range.mp hi; omega
  have he : ((n+(n-1-i):ℕ) : ZMod T) = -((i+1:ℕ) : ZMod T) := by
    rw [eq_neg_iff_add_eq_zero,← Nat.cast_add,h,ZMod.natCast_self]
  simp only [F,he,minus,Nat.cast_add_one,neg_add_rev,add_assoc]
  rw [hs]
  congr 2
  ring

end KS.RealTime.Arc
