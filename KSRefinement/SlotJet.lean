import KSRefinement.MatrixJet

/-!
# The two-slot estimates control the gradient and Hessian as maps
-/
noncomputable section
namespace KS.Flat
open Smooth Decay Finset Real Filter Topology Block
open scoped Classical Matrix
set_option synthInstance.maxSize 1024

variable {I Z : Type} [Fintype I] [DecidableEq I] [PseudoMetricSpace Z]
  {f : (I → ℝ) → ℝ} {p : I → Z} {x : I → ℝ} {n : ℕ} {η C : ℝ}

theorem unit_snoc {m : Fin n → I → ℝ} (hm : ∀ i, ‖m i‖ ≤ 1) (i : I)
    (k : Fin (n+1)) : ‖(Fin.snoc m (unit i) : Fin (n+1) → I → ℝ) k‖ ≤ 1 := by
  cases k using Fin.lastCases with
  | last => simp [unit_norm]
  | cast k => simpa using hm k

theorem SlotDecay.units (h : SlotDecay p η C n f x) (hc : 0 ≤ C)
    {m : Fin n → I → ℝ} (hm : ∀ i, ‖m i‖ ≤ 1)
    (a b : Fin n) (i j : I) (hi : m a = unit i) (hj : m b = unit j) :
    ‖iteratedFDeriv ℝ n f x m‖ ≤ C * exp (-η * dist (p i) (p j)) :=
  (h m a b i j hi hj).trans (mul_le_of_le_one_right (by positivity)
    (prod_le_one₀ (fun _ _ => norm_nonneg _) (fun i _ => hm i)))

theorem SlotDecay.gradient_jet (hc : 0 ≤ C)
    (hs : ∀ k : ℕ, ContDiffAt ℝ k f x)
    (h : ∀ k, k ≤ n → SlotDecay p η C (k+1) f x) :
    AtBound n (gradVec f) x C := by
  refine AtBound.pi hc fun i => ⟨hc,smooth_fixedDir (hs (n+1)) (unit i),fun k hk =>
    multilinear_unit_bound hc _ fun m hm => ?_⟩
  change ‖iteratedFDeriv ℝ k (fixedDir f (unit i)) x m‖ ≤ C
  rw [iterated_fixedDir (hs (k+1))]
  simpa using (h k hk).units hc (unit_snoc hm i) (Fin.last k) (Fin.last k)
    i i (Fin.snoc_last ..) (Fin.snoc_last ..)

theorem SlotDecay.hessian_jet (hη : 0 < η) (hc : 0 ≤ C)
    (hs : ∀ k : ℕ, ContDiffAt ℝ k f x)
    (h : ∀ k, k ≤ n → SlotDecay p η C (k+2) f x) :
    MatrixJet n p p ⟨η,C,hη,hc⟩ (hessian f) x := by
  intro i j
  have he : (fun y => hessian f y i j) =ᶠ[𝓝 x] fixedDir (fixedDir f (unit j)) (unit i) := by
    have hf : ContDiffAt ℝ 2 f x := hs 2
    filter_upwards [hf.eventually (by norm_num)] with y hy
    have hd := (ContinuousLinearMap.apply ℝ ℝ (unit j)).hasFDerivAt.comp y
      (twice hy).hasFDerivAt
    exact (DFunLike.congr_fun hd.fderiv (unit i)).symm
  refine AtBound.congr ?_ he
  change AtBound n _ x (C * exp (-η * dist (p i) (p j)))
  refine ⟨by positivity,smooth_fixedDir (smooth_fixedDir (hs (n+2)) _) _,fun k hk =>
    multilinear_unit_bound (by positivity) _ fun m hm => ?_⟩
  rw [iterated_fixedDir (smooth_fixedDir (hs (k+2)) _),iterated_fixedDir (hs (k+2))]
  exact (h k hk).units hc (unit_snoc (unit_snoc hm i) j) (Fin.last k).castSucc
    (Fin.last (k+1)) i j (by simp) (by simp)

theorem SlotDecay.mono {D : ℝ} (h : SlotDecay p η C n f x) (hcd : C ≤ D) :
    SlotDecay p η D n f x := by
  intro m a b i j hi hj
  exact (h _ _ _ _ _ hi hj).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hcd (exp_pos _).le) (prod_nonneg fun _ _ => norm_nonneg _))

theorem free_jet {S : Schedule} (A : Interaction S) (hA : A.Regular) (k n : ℕ) :
    ∃ a : KernelCost, ∀ N T, ∀ [NeZero N] [NeZero T], ∀ B m, ∀ {t : ℝ}, |t| ≤ 1 →
      ∀ x : Source N T k → ℝ, ‖x‖ < 1/3 →
        AtBound n (gradVec (freeEnergy A m t B)) x a.size ∧
        MatrixJet n (finePos N T k) (finePos N T k) a (hessian (freeEnergy A m t B)) x := by
  choose M hm hh using free_decay A hA k
  let C := ∑ j ∈ range (n+3), M j
  have hc : 0 ≤ C := sum_nonneg fun i _ => hm i
  have hη : 0 < S.μ/6 := by have := S.positive; positivity
  refine ⟨⟨_,_,hη,hc⟩,?_⟩
  intro N T _ _ B m t ht x hx
  have hs (l : ℕ) := freeEnergy_smooth A hA m l ht B hx
  have he (j : ℕ) (hj : j ≤ n+2) : SlotDecay (finePos N T k) (S.μ/6) C j
      (freeEnergy A m t B) x :=
    (hh j N T B m ht x hx).mono (single_le_sum (f := M)
      (fun i _ => hm i) (mem_range.mpr (Nat.lt_succ_of_le hj)))
  exact ⟨SlotDecay.gradient_jet hc hs (fun l hl => he _ (by omega)),
    SlotDecay.hessian_jet hη hc hs fun l hl => he _ (by omega)⟩

end KS.Flat
