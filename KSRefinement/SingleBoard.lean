import KSRefinement.TileHistory
import KSRefinement.TorusPattern

/-!
# One-scale chessboards of actual blocked plaquettes

Only reflection positivity of the original law is used. Pulling an
event back to the fine torus commutes with the appropriate plane at
the fine spacing. Arbitrary integer origins are allowed.
-/

noncomputable section
namespace KS.Tile.Layout
open Trial Grid Axial Binary Cover Torus MeasureTheory Reflection Chessboard

variable {N T n : ℕ} [NeZero N] [NeZero T] (L : Layout N T)

def test (n : ℕ) (d : ℝ) (c : Site) : Set (States N T n) :=
  L.V n ⁻¹' bad d c

def factor (n : ℕ) := 2^(n-L.i)

theorem measured (n : ℕ) (d : ℝ) (c : Site) : MeasurableSet (L.test n d c) :=
  (L.measurable_V n) (measurable_bad _ _)

omit [NeZero N] [NeZero T] in
theorem test_congr (n : ℕ) (d : ℝ) {x y : Site}
    (h : project (L.space*4*8) (L.time*4*8) x = project (L.space*4*8) (L.time*4*8) y) :
    L.test n d x = L.test n d y := by
  ext U
  exact ⟨bad_periodic (L.periodic n U) h,bad_periodic (L.periodic n U) h.symm⟩

theorem of_project (n : ℕ) (d : ℝ) (a : Phase) (y : Site) :
    L.test n d (origin a y) = L.test n d
      (corner a (project (L.space*4) (L.time*4) y)) :=
  L.test_congr n d (periodic_origin a y)

theorem test_reflected (h : L.i ≤ n) (d : ℝ) (c : Site) (P : Plane) :
    (P.scale (L.factor n)).onGrid ⁻¹' L.test n d c = L.test n d (P.box 8 c) := by
  ext U
  simp only [test,V,Set.mem_preimage,factor,P.endpoint_reflection h,P.lift_reflection,P.bad_iff]

theorem test_depends (h : L.i ≤ n) (d : ℝ) (c : Site) {U V : States N T n}
    (ha : Agree (cube (L.factor n • c) 0 (8*(L.factor n:ℤ))) (lift U) (lift V)) :
    U ∈ L.test n d c ↔ V ∈ L.test n d c := by
  rw [test,Set.mem_preimage,Set.mem_preimage,L.V_eq h,L.V_eq h]
  exact bad_local d _ _ ha

omit [NeZero N] [NeZero T] in
theorem scaled_width (h : L.i ≤ n) : N*2^n = L.space*4*(8*L.factor n) := by
  rw [← mul_assoc,← L.width,mul_assoc,factor,← pow_add,Nat.add_sub_of_le h]

omit [NeZero N] [NeZero T] in
theorem scaled_height (h : L.i ≤ n) : T*2^n = L.time*4*(8*L.factor n) := by
  rw [← mul_assoc,← L.height,mul_assoc,factor,← pow_add,Nat.add_sub_of_le h]

theorem pattern (h : L.i ≤ n) (d : ℝ) (a : Phase) :
    Pattern (L.factor n • (4 • anchor a)) (8*L.factor n)
      (fun z : L.Tiles => L.test n d (corner a z)) := by
  constructor
  · exact fun z => L.measured _ _ _
  · intro z U V ha
    apply L.test_depends h
    rw [corner,origin,smul_add,smul_comm (L.factor n) 8,← mul_smul (8:ℕ) (L.factor n)]
    rw [Nat.cast_mul,Nat.cast_ofNat] at ha
    exact ha
  intro P z
  rw [← P.scale_placed (4 • anchor a) 8 (L.factor n),L.test_reflected h]
  unfold corner origin
  have hb : (P.placed (4 • anchor a) 8).box 8 (4 • anchor a + 8 • site z) =
      4 • anchor a + 8 • P.box 1 (site z) := by
    simpa only [Nat.cast_ofNat] using P.placed_box (4 • anchor a) (site z) 8
  rw [hb]
  exact L.of_project n d a (P.box 1 (site z))

omit [NeZero N] [NeZero T] in
theorem even_tiles : EvenSizes (L.space*4) (L.time*4) :=
  ⟨dvd_mul_of_dvd_right (by decide) _,dvd_mul_of_dvd_right (by decide) _⟩

omit [NeZero N] [NeZero T] in
theorem even_cells : EvenSizes (L.space*2) (L.time*2) :=
  ⟨dvd_mul_left _ _,dvd_mul_left _ _⟩

theorem single_board (h : L.i ≤ n) {μ : Measure (States N T n)} (hμ : Plane.Positive μ)
    (d : ℝ) (a : Fin 8) : Board (fine μ (L.event n d a)) :=
  Torus.single hμ L.even_tiles (L.scaled_width h) (L.scaled_height h) L.index
    (L.pattern h d (phase a))

end KS.Tile.Layout
