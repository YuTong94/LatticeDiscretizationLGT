import KSRefinement.TrackCutTransport

/-!
# One-link derivatives in the ambient chart

Fix a link and vary its terminal quaternion. A single first-order
bound on this partial derivative controls both physical derivatives.
No number of links enters this reduction.
-/
noncomputable section
namespace KS.Microscopic.Path
open Wilson Energy Real MeasureTheory Function Filter Topology Finset Cube Set Metric
open scoped Classical RealInnerProductSpace
set_option synthInstance.maxSize 2048
variable {N : ℕ} [NeZero N] {s r b c d : ℝ} {U V W : Config N}
  {X Y Z : Frame N} {P R Q H : Motion N}

open Smooth
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ} {x : E}
  {A B C D : ℝ} {f g : E → Motion N} {a : E → ℝ}

variable {p : Data N} {v : ℝ → Motion N} {l : ℝ}

variable {e : Link N} {j : Fin 3}
variable {H K : Data N → ℝ}
open Hamiltonian
variable {i : Link N × Fin 3}
variable {x₀ : Angular N} {δ : ℝ}

def place (e : Link N) : Quat →L[ℝ] Frame N :=
  ContinuousLinearMap.pi fun l => if l = e then ContinuousLinearMap.id ℝ Quat else 0

omit [NeZero N] in
theorem place_at (e l : Link N) (v : Quat) :
    place e v l = if l = e then v else 0 := by
  change (if l = e then ContinuousLinearMap.id ℝ Quat else 0) v = _
  split <;> rfl

theorem place_le (e : Link N) (v : Quat) : ‖place e v‖ ≤ ‖v‖ := by
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun l => ?_
  rw [place_at]
  split
  · exact le_rfl
  rw [norm_zero]
  exact norm_nonneg _

def atLink (e : Link N) : Quat →L[ℝ] Data N := endpointVec.comp (place e)

omit [NeZero N] in
theorem atLink_at (e : Link N) (v : Quat) : atLink e v = (0,place e v,0) := rfl

theorem atLink_le (e : Link N) (v : Quat) : ‖atLink e v‖ ≤ ‖v‖ := by
  rw [atLink_at]
  exact norm_prod_le_iff.mpr ⟨(norm_zero.trans_le (norm_nonneg _)),
    norm_prod_le_iff.mpr ⟨place_le e v,norm_zero.trans_le (norm_nonneg _)⟩⟩

omit [NeZero N] in
theorem atLink_gen (p : Data N) (i : Link N × Fin 3) :
    atLink i.1 (Axial.gen i.2 * p.2.1 i.1) = direction i p := by
  have hb : place i.1 (Axial.gen i.2 * p.2.1 i.1) = basis p.2.1 i.1 i.2 :=
    funext fun l => place_at _ _ _
  rw [atLink_at,hb]; rfl

def column (H : Data N → ℝ) (e : Link N) (p : Data N) :=
  (fderiv ℝ H p).comp (atLink e)

theorem column_at (H : Data N → ℝ) (e : Link N) (p : Data N) (v : Quat) :
    column H e p v = fixedDir H (atLink e v) p := rfl

omit [NeZero N] in
theorem column_left (H : Data N → ℝ) (i : Link N × Fin 3) (p : Data N) :
    leftD i H p = column H i.1 p (Axial.gen i.2 * p.2.1 i.1) := by
  rw [column,ContinuousLinearMap.comp_apply,atLink_gen]; rfl

theorem column_good (h : Good H) (e : Link N) : Good (column H e) :=
  fun _ hp n => (h.df hp n).clm_comp contDiffAt_const

theorem column_jet (hs : ContDiffAt ℝ (n+1) H p)
    (h : ∀ v, ‖v‖ ≤ 1 → AtBound n (fixedDir H (atLink e v)) p C) :
    AtBound n (column H e) p C := by
  have hc := (h 0 (by simp)).nonneg
  have hd : ContDiffAt ℝ n (column H e) p :=
    (hs.fderiv_right (m := n) le_rfl).clm_comp contDiffAt_const
  refine ⟨hc,hd,fun k hk => Flat.multilinear_unit_bound hc _ fun m hm => ?_⟩
  refine ContinuousLinearMap.opNorm_le_of_unit_norm hc ?_
  intro v hv
  let L : (Quat →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ v
  have hh : ‖iteratedFDeriv ℝ k (L ∘ column H e) p m‖ ≤ C := (h v hv.le).apply hk hm
  rw [L.iteratedFDeriv_comp_left hd (by exact_mod_cast hk)] at hh
  exact hh

theorem column_to_left (hp : Within p) (h : AtBound n (column H i.1) p C) :
    AtBound n (leftD i H) p (2^n*C * (2^n*1*max 2 1)) := by
  rw [funext (column_left H i)]
  exact h.clm_apply ((AtBound.const (Axial.gen_norm i.2)).ringMul
    ((AtBound.identity hp.bound n).snd.fst.proj i.1))

theorem physical_first (h : AtBound 1 (column H e) (inputs U W s) C) (j : Fin 3) :
    |leftD (e,j) H (inputs U W s)| ≤ C := by
  rw [column_left,← Real.norm_eq_abs]
  refine (ContinuousLinearMap.le_opNorm _ _).trans ((mul_le_of_le_one_right
    (norm_nonneg _) ?_).trans h.value)
  change ‖Axial.gen j * base W e‖ ≤ 1
  rw [norm_mul,show ‖base W e‖ = 1 from Axial.unit_norm _,mul_one]
  exact Axial.gen_norm _

theorem physical_second (hp : Within (inputs U W s))
    (h : AtBound 1 (column H e) (inputs U W s) C) (j : Fin 3) :
    |leftD (e,j) (leftD (e,j) H) (inputs U W s)| ≤ 8*C := by
  have hd := (column_to_left (i := (e,j)) hp h).derivative.value
  have he : ‖direction (e,j) (inputs U W s)‖ ≤ 1 :=
    norm_prod_le_iff.mpr ⟨by simp [direction],norm_prod_le_iff.mpr
      ⟨basis_le (base_le W) e j,by simp [direction]⟩⟩
  rw [← Real.norm_eq_abs,leftD]
  refine (ContinuousLinearMap.le_opNorm _ _).trans ((mul_le_of_le_one_right
    (norm_nonneg _) he).trans (hd.trans ?_))
  norm_num
  linarith

end KS.Microscopic.Path
