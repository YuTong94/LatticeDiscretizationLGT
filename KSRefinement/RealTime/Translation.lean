import KSRefinement.RealTime.Transfer
import KSRefinement.PhysicalComparisonBounds
import KSRefinement.TorusSlices

/-!
# Translation of the full space-time law and of the block map
-/
noncomputable section
namespace KS.RealTime
open MeasureTheory Wilson Function Trial Grid Cover
set_option synthInstance.maxSize 2048

variable {N T n i : ℕ}

def shift (u : ZMod T) (x : SpaceTime N T) : SpaceTime N T :=
  (fun j => x.1 (u+j),fun j => x.2 (u+j))

theorem continuous_shift (u : ZMod T) : Continuous (@shift N T u) :=
  (continuous_pi fun _ => (continuous_apply _).comp continuous_fst).prodMk
    (continuous_pi fun _ => (continuous_apply _).comp continuous_snd)

theorem shift_lift (u : ℤ) (x : SpaceTime N T) :
    lift (shift u x) = Binary.translate (point u 0 0) (lift x) := by
  funext e
  rcases e with ⟨s,j⟩
  simp only [lift,Binary.translate,Cover.shift_apply,project_add]
  simp [oriented,shift,project,point]

variable [NeZero N] [NeZero T]

theorem shift_endpoint (hi : i ≤ n) (u : ℤ) (x : States N T n) :
    Binary.endpoint N T n i (shift ((u:ZMod (T*2^n)) * ↑(2^(n-i):ℕ)) x) =
      shift u (Binary.endpoint N T n i x) := by
  apply lift_injective
  rw [Binary.lift_endpoint hi,shift_lift,Binary.lift_endpoint hi,
    show (u:ZMod (T*2^n)) * ↑(2^(n-i):ℕ) = ((↑(2^(n-i):ℕ)*u:ℤ):ZMod (T*2^n))
      by push_cast; ring,shift_lift,
    ← Binary.translate_iterate Binary.translate_raw]
  have he : (2^(n-i):ℕ) • point u 0 0 = point (↑(2^(n-i):ℕ)*u) 0 0 := by
    funext j
    fin_cases j <;> simp [point]
  rw [he]

theorem shift_base (u : ZMod T) :
    MeasurePreserving (shift u) (productHaar N T) (productHaar N T) := by
  let := Torus.product_left N T
  apply haar_preserving _ _ (continuous_shift u)
  · exact fun x => ⟨shift (-u) x, by simp [shift]⟩
  exact fun _ _ => rfl

omit [NeZero N] in
theorem shift_weight (K : SlabKernel N) (u : ZMod T) (x : SpaceTime N T) :
    slabWeight K (shift u x) = slabWeight K x := by
  unfold slabWeight
  simpa only [shift,Equiv.coe_addLeft,add_assoc] using
    Equiv.prod_comp (Equiv.addLeft u)
      (fun j => K (x.1 j) (gauge (x.2 j) (x.1 (j+1))))

theorem shift_integral (d : SlabLaw N T) (u : ZMod T) {f : SpaceTime N T → ℝ}
    (hf : Measurable f) :
    (∫ x, f (shift u x) ∂d.μ) = ∫ x, f x ∂d.μ := by
  have hn : ∀ᵐ x ∂productHaar N T, slabDensity d.kernel x < ⊤ := by
    refine ae_of_all _ fun x => ENNReal.mul_lt_top ?_ ENNReal.ofReal_lt_top
    exact ENNReal.inv_lt_top.mpr (slabPartition_pos T d.kernel d.continuous d.positive)
  have hd := measurable_slabDensity (T := T) d.kernel d.continuous
  have h := shift_base (N := N) u
  have hm : Measurable (fun x => (slabDensity d.kernel x).toReal • f x) :=
    hd.ennreal_toReal.smul hf
  rw [d.density,slabMeasure,integral_withDensity_eq_integral_toReal_smul hd hn,
    integral_withDensity_eq_integral_toReal_smul hd hn]
  have he := integral_map (μ := productHaar N T) h.measurable.aemeasurable hm.aestronglyMeasurable
  rw [h.map_eq] at he
  exact Eq.trans (by simp only [slabDensity,shift_weight]) he.symm

variable {α : Type} (M : Model N) (γ : α → Rectangle)

theorem shifted_read (a : α) (T n b : ℕ) [NeZero T] (u : ℤ) (x : States N T n) :
    (samples M γ n T b).read a u x =
      M.value T [γ a] n (shift ((u:ZMod (T*2^n)) * ↑b) x) := by
  change _ = M.insertion _ _ (x.1 (_+0))
  rw [add_zero]
  rfl

theorem discrepancy_at (a : α) (hi : i ≤ n) (u : ℤ) :
    (∫ x, |(samples M γ n T (2^(n-i))).read a u x -
      (samples M γ i T 1).read a u (Binary.endpoint N T n i x)| ∂((M.lattice T).laws n).μ)
      = M.meanDiscrepancy T [γ a] n i := by
  have hm : Measurable (M.discrepancy T [γ a] n i) :=
    continuous_abs.measurable.comp (((M.lattice T).family [γ a]).measurable n |>.sub
      ((((M.lattice T).family [γ a]).measurable i).comp (Binary.measurable_endpoint _ _ _ _)))
  rw [Model.meanDiscrepancy,← shift_integral _ ((u:ZMod (T*2^n))*((2^(n-i):ℕ):ZMod (T*2^n))) hm]
  apply integral_congr_ae
  refine ae_of_all _ fun x => ?_
  simp only [shifted_read,Model.discrepancy,shift_endpoint hi,Nat.cast_one,mul_one]

def increment (γ : Rectangle) (T n j : ℕ) [NeZero T] (x : States N T n) :=
  |M.insertion [γ] n (x.1 0) - M.insertion [γ] n (x.1 j)|

theorem increment_meas (γ : Rectangle) (T n j : ℕ) [NeZero T] :
    Measurable (increment M γ T n j) :=
  continuous_abs.measurable.comp
    ((((M.loop [γ] n).measurable).comp ((measurable_pi_apply 0).comp measurable_fst)).sub
      (((M.loop [γ] n).measurable).comp ((measurable_pi_apply _).comp measurable_fst)))

theorem increment_at (a : α) (T n b j : ℕ) [NeZero T] (u : ℤ) :
    (∫ x, |(samples M γ n T b).read a u x - (samples M γ n T b).read a (u+j) x|
      ∂((M.lattice T).laws n).μ) =
    ∫ x, increment M (γ a) T n (j*b) x ∂((M.lattice T).laws n).μ := by
  rw [← shift_integral _ ((u:ZMod (T*2^n))*(b:ZMod (T*2^n))) (increment_meas M (γ a) T n (j*b))]
  apply integral_congr_ae
  exact ae_of_all _ fun x => by simp [samples,readAt,loop,increment,shift,add_mul]

end KS.RealTime
