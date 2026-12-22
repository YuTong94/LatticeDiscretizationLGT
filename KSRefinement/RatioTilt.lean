import KSRefinement.RatioTerm

/-!
# The total change in the tilt and its derivatives at the origin

The Gram term cancels. Interpolate the sum of the remaining terms on
the displacement ball to get the required finite jet. This step uses
ordinary Fréchet bounds, before conversion into bounds on coordinates.
-/
noncomputable section
namespace KS.Tile.ShellChart
open Flat Axial Trial Grid Block Smooth Filter Topology
open scoped Classical Matrix
set_option synthInstance.maxSize 1024
variable {S : Schedule} {A : Interaction S} {k m n N T : ℕ} [NeZero N] [NeZero T]
  {s C D : ℝ} {u : ℕ → ℝ} (Q : ShellChart A k)

open Finset Real
variable {p q : ℝ}

open Decay

theorem term_comparison (hA : A.Regular) (ha : Q.R.Adequate)
    (h : A.ComparedAt p) (hq : 0 < q) (hl : q < p) :
    ∃ s : ℝ, 0 < s ∧ ∃ u : ℕ → ℝ, Subexponential u ∧
    ∀ i j l n y, ‖y‖ < s → ∀ d e,
      ‖Q.cubeTerm (j+S.k*n) d i e y - Q.cubeTerm (l+S.k*n) d i e y‖ ≤
        u i * ((S.s:ℝ)^(-q))^n := by
  obtain ⟨a,ha',u,hu,h₁⟩ := Q.axis_comparison hA ha h hq hl
  obtain ⟨b,hb,v,hv,h₂⟩ := Q.bond_comparison hA (h.lower hl.le)
  obtain ⟨c,hc,w,hw,h₃⟩ := Q.inherited_comparison hA (h.lower hl.le)
  refine ⟨_,lt_min ha' (lt_min hb hc),_,hu.max (hv.max hw),?_⟩
  intro i j l n y hy d e
  obtain ⟨h₄,h₅⟩ := lt_min_iff.mp hy
  obtain ⟨h₆,h₇⟩ := lt_min_iff.mp h₅
  have hn : 0 ≤ ((S.s:ℝ)^(-q))^n := by positivity
  rcases e with e|e|e
  · exact (h₁ i j l n y h₄ d e).trans (mul_le_mul_of_nonneg_right (le_max_left ..) hn)
  · exact (h₂ i j l n y h₆ d e).trans (mul_le_mul_of_nonneg_right
      ((le_max_left ..).trans (le_max_right ..)) hn)
  exact (h₃ i j l n y h₇ d e).trans (mul_le_mul_of_nonneg_right
    ((le_max_right ..).trans (le_max_right ..)) hn)

theorem origin_comparison (hA : A.Regular) (ha : Q.R.Adequate)
    (h : A.ComparedAt p) (hq : 0 < q) (hl : q < p) :
    ∃ s : ℝ, 0 < s ∧ ∃ u : ℕ → ℝ, Subexponential u ∧
    ∀ i j l n x, ‖x‖ < s → ∀ d z,
      ‖Q.atOrigin (j+S.k*n) (cubeInput i x) d z - Q.atOrigin (l+S.k*n) (cubeInput i x) d z‖ ≤
        u i * ((S.s:ℝ)^(-q))^n := by
  obtain ⟨s,hs,u,hu,hh⟩ := Q.term_comparison hA ha h hq hl
  refine ⟨s,hs,_,(tilt_majorant k).mul hu,?_⟩
  intro i j l n x hx d z
  have hy : ‖(x,(0:CubeSlice i k))‖ < s := by rw [Prod.norm_def,norm_zero]; exact max_lt hx hs
  rw [mul_assoc (tiltSize k i)]
  exact collectAt_compare _ (mul_nonneg (hu.nonneg i) (by positivity)) (hh i j l n _ hy d) z

theorem term_bound (hA : A.Regular) (ha : Q.R.Adequate) (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N T, ∀ [NeZero N] [NeZero T], ∀ l j : ℕ, ∀ U : SpaceTime N T,
      Q.near U → ∀ e w, AtBound m (Q.term l U j e) w C := by
  have hn : 1 ≤ m+1 := Nat.succ_le_succ (Nat.zero_le _)
  obtain ⟨a,h₁⟩ := Q.global_morse_control hA ha hn
  obtain ⟨b,h₂⟩ := Q.correction_control hA ha hn
  obtain ⟨C,hc,h₃⟩ := Q.haar_bound hA ha m
  obtain ⟨D,hd,h₄⟩ := Q.inherited_bound hA ha m
  have h₀ := add_nonneg a.nonneg b.nonneg
  refine ⟨max (a.size+b.size) (max C D),h₀.trans (le_max_left ..),?_⟩
  intro N T _ _ l j U hU e w
  rcases e with e|e|e
  · by_cases hj : j = 0
    · refine (((h₁ N T l U hU e w).bound.add (h₂ N T l U hU e w).bound).lower
        (Nat.le_succ m)).mono (le_max_left ..) |>.congr ?_
      exact Eventually.of_forall fun y => by rw [axis_term,ite_eq_left hj]; rfl
    have hz : ‖(0:ℝ)‖ ≤ max (a.size+b.size) (max C D) := by
      rw [norm_zero]; exact h₀.trans (le_max_left ..)
    refine (AtBound.const hz).congr (Eventually.of_forall fun y => ?_)
    rw [axis_term,ite_eq_right hj]
  · exact (h₃ N T l j U hU e w).mono ((le_max_left ..).trans (le_max_right ..))
  exact (h₄ N T l j U hU e w).mono ((le_max_right ..).trans (le_max_right ..))

theorem tilt_comparison (hA : A.Regular) (ha : Q.R.Adequate)
    (h : A.ComparedAt p) (hq : 0 < q) (hl : q < p) (d : ℕ) :
    ∃ s : ℝ, 0 < s ∧ ∃ u : ℕ → ℝ, Subexponential u ∧
    ∀ i j l n x, ‖x‖ < s → ∀ e, AtBound d (fun y =>
      Q.tilt (j+S.k*n) (cubeInput i x) e y - Q.tilt (l+S.k*n) (cubeInput i x) e y) 0
        (u i * ((S.s:ℝ)^(-q))^n) := by
  obtain ⟨b,hb,hb'⟩ := exists_between hl
  obtain ⟨a,ha',u,hu,h₁⟩ := Q.term_comparison hA ha h (hq.trans hb) hb'
  obtain ⟨m,_,hm⟩ := higher_rate d hq hb
  obtain ⟨C,hc,hC⟩ := hm (half_lt_self ha')
  obtain ⟨D,hd,hD⟩ := Q.term_bound hA ha m
  let v (i : ℕ) := max (u i) (D+D)
  have hv : Subexponential v := hu.max (Subexponential.const (by positivity))
  refine ⟨_,lt_min ha' Q.small_cube,_,(tilt_majorant k).mul
    ((Subexponential.const (zero_le_one.trans hc)).mul hv),?_⟩
  intro i j l n x hx e
  obtain ⟨hx',hx''⟩ := lt_min_iff.mp hx
  let U := cubeInput i x
  have hU : Q.near U := Q.cube_near i hx''.le
  let I := j+S.k*n
  let J := l+S.k*n
  have hn : 0 ≤ log S.s * n := mul_nonneg (log_pos S.large).le (Nat.cast_nonneg _)
  have h₂ (r : CubeTilt i k) : AtBound d (fun y => Q.term I U e r y - Q.term J U e r y)
      0 (C * v i * ((S.s:ℝ)^(-q))^n) := by
    rw [S.rate_eq]
    apply hC (CubeSlice i k) (hv.nonneg i) hn _ _ _ 0 (by simpa using half_pos ha')
    · exact fun y _ => ((hD _ _ I e U hU r y).sub (hD _ _ J e U hU r y)).mono (le_max_right ..)
    intro y hy
    rw [← S.rate_eq]
    have he : ‖(x,y)‖ < a := by rw [Prod.norm_def]; exact max_lt hx' hy
    exact (h₁ i j l n _ he e r).trans (mul_le_mul_of_nonneg_right (le_max_left ..) (by positivity))
  rw [mul_assoc (tiltSize k i)]
  refine (AtBound.total (f := fun r y => Q.term I U e r y - Q.term J U e r y) h₂).congr
    (Eventually.of_forall fun y => ?_)
  simp only [I,J,U,Q.tilt_eq (Q.regular hU),add_sub_add_left_eq_sub,sum_sub_distrib]

end KS.Tile.ShellChart
