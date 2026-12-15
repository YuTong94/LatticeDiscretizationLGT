import KSRefinement.CubeExpansion
import KSRefinement.ReconstructionAngles
import KSRefinement.InteriorFamily

/-!
# Uniform joint derivatives at the center of every cubic torus

The two bounded fields on the cover carry the coarse logarithms
and the fluctuation coordinates. At each cube size their restrictions
are contractions. Locality bounds the error of replacing a function
by one at the next smaller size, uniformly on a common product ball.
-/
noncomputable section
namespace KS.Tile.ShellChart
open KS.Flat KS.Axial KS.Grid Decay Filter Topology Trial Block Cube Wilson
open scoped Classical NNReal
set_option synthInstance.maxSize 2048
variable {S : Schedule} {A : Interaction S} {N T k m : ℕ} [NeZero N] [NeZero T]
  {U W : SpaceTime N T} {x : Source N T k → ℝ} {g : Frame} (Q : ShellChart A k)


open Smooth Box Real

abbrev ChartInputs := LogField × LogField

def sampleChart (i k : ℕ) (p : ChartInputs) : CubeData i k :=
  (p.1,Box.noise k 0 p.2)

theorem sample_norm (i k : ℕ) (p : ChartInputs) : ‖sampleChart i k p‖ ≤ ‖p‖ :=
  norm_prod_le_iff.mpr ⟨norm_fst_le p,(noise_norm k _ _).trans (norm_snd_le p)⟩

def angleRow (m i : ℕ) (e : Source (i+1) (i+1) k) (p : ChartInputs) :=
  Q.cubeAngles m i (sampleChart i k p) e

theorem angle_majorant (hA : A.Regular) (n : ℕ) :
    ∃ s : ℝ, 0 < s ∧ ∃ u : ℕ → ℝ, Subexponential u ∧
      ∀ m i e p, ‖p‖ < s → AtBound n (Q.angleRow m i e) p (u i) := by
  obtain ⟨s,hs,u,hu,h⟩ := Q.displaced_angles hA n
  have h₁ := Subexponential.const zero_le_one
  refine ⟨min s 1,lt_min hs zero_lt_one,_,hu.compose (h₁.max h₁) n,?_⟩
  intro m i e p hp
  obtain ⟨ht,hp'⟩ := lt_min_iff.mp hp
  have hf := h m i _ ((sample_norm i k p).trans_lt ht)
  have hid := AtBound.unitBall hp'.le n
  exact (AtBound.comp (f := sampleChart i k) (x := p)
    hf (hid.fst.prod (hid.snd.contraction (Box.noise k (0 : Point (i+1) (i+1))) (noise_norm k _)))).proj e

theorem angle_bounds (hA : A.Regular) (ha : Q.R.Adequate) (n : ℕ) :
    ∃ s C : ℝ, 0 < s ∧ 0 ≤ C ∧ ∀ m i e, pairRoot (i+1) (i+1) k e = 0 →
      ∀ x, ‖x‖ < s → AtBound n (Q.angleRow m i e) x C := by
  obtain ⟨s,hs,a,h⟩ := Q.angle_locality hA ha
  obtain ⟨t,ht,u,hu,hb⟩ := Q.angle_majorant hA (n+1)
  let R := min t (s/12)
  have hr : 0 < R := lt_min ht (by positivity)
  let b : KernelCost := ⟨a.rate/2,a.size,half_pos a.pos,a.nonneg⟩
  obtain ⟨C,hC,hc⟩ := interior_family (E := ChartInputs) n b (half_lt_self hr) hu
  refine ⟨R/2,C,half_pos hr,hC,?_⟩
  intro m i e he
  let P := fun i (f : ChartInputs → ℝ) => ∃ l, pairRoot (i+1) (i+1) k l = 0 ∧
    f = Q.angleRow m i l
  apply hc P _ _ i _ ⟨e,he,rfl⟩
  · rintro i f ⟨l,_,rfl⟩ x hx
    exact hb m i l x (hx.trans_le (min_le_left ..))
  rintro i f ⟨l,hl,rfl⟩
  let l' := copyAxis k (0 : Point (i+2) (i+2)) (0 : Point (i+1) (i+1)) l
  have hl' : pairRoot (i+1) (i+1) k l' = 0 := by
    unfold l'
    rw [pairRoot_copy,hl,copy_center]
  refine ⟨_,⟨l',hl',rfl⟩,fun x hx => ?_⟩
  have hz : Box.Fits (i+1+1) (i+1+1) ((i:ℝ)/2) := by
    constructor <;> push_cast <;> linarith
  have hy : Box.Fits (i+1) (i+1) ((i:ℝ)/2) := by
    constructor <;> push_cast <;> linarith
  have hv := angles_small ((norm_fst_le x).trans (hx.le.trans (min_le_right t (s/12))))
  rw [Real.norm_eq_abs]
  change _ ≤ a.size * exp (-(a.rate/2)*i)
  rw [show -(a.rate/2)*(i:ℝ) = -a.rate*(i/2:ℝ) by ring]
  exact h _ _ _ _ m _ _ (hv.regular 0) (hv.regular 0) 0 0 _ (by positivity) hz hy
    (periodic_match hz hy 0 0 (fun _ _ => rfl)) _ _ (noise_matches k hy 0 0 x.2) l hl

end KS.Tile.ShellChart
