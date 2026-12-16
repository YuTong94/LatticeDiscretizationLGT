import KSRefinement.Wilson

/-!
# The geometric data of the equal-time insertion

A side is specified in units of the initial spacing. The trace of a
closed transport can be read starting at either endpoint of any cut
and in either orientation, including after a common flow time.
-/

noncomputable section
namespace KS.Paper
open Wilson

variable {N : ℕ}

/-- This applies to both side counts and to representatives of both
base coordinates before reduction modulo the spatial period. -/
theorem mesh_length (a₀ : ℝ) (k n : ℕ) :
    (a₀ / 2 ^ n) * ((k * 2 ^ n : ℕ) : ℝ) = a₀ * k := by
  push_cast
  field_simp
  ring

theorem rectangle_mesh (r : Rectangle) (N n : ℕ) (a₀ : ℝ) :
    let ℓ := r.onMesh N n
    ℓ.time = r.time ∧
    ℓ.base = (↑(r.x * 2^n), ↑(r.y * 2^n)) ∧
    ℓ.path = rectangle ℓ.base (r.width * 2^n) (r.height * 2^n) ∧
    (a₀ / 2 ^ n) * ((r.width * 2 ^ n : ℕ) : ℝ) = a₀ * r.width ∧
    (a₀ / 2 ^ n) * ((r.height * 2 ^ n : ℕ) : ℝ) = a₀ * r.height :=
  ⟨rfl, rfl, rfl, mesh_length .., mesh_length ..⟩

/-- A signed integer coordinate and its representative in the initial
period describe the same vertex on every refined lattice. -/
theorem signed_coordinate (N : ℕ) [NeZero N] (x : ℤ) (n : ℕ) :
    (((x : ZMod N).val * 2^n : ℕ) : ZMod (N*2^n)) = (x : ZMod (N*2^n)) * 2^n := by
  have h : ((x : ZMod N).val : ℤ) ≡ x [ZMOD (N : ℤ)] :=
    (ZMod.intCast_eq_intCast_iff _ x N).mp (by rw [Int.cast_natCast, ZMod.natCast_zmod_val])
  have hk : ((x : ZMod N).val : ℤ) * 2^n ≡ x * 2^n [ZMOD ((N*2^n : ℕ) : ℤ)] := by
    push_cast
    exact h.mul_right'
  have eq := (ZMod.intCast_eq_intCast_iff _ _ (N*2^n)).mpr hk
  push_cast at eq ⊢
  exact eq

/-- The same rectangle data work for all mesh levels, even when the
chosen lift of the base point has negative coordinates. -/
theorem signed_origin (N : ℕ) [NeZero N] (x y : ℤ) (w h : ℕ) (s : ℝ) (hs : 0 < s) :
    ∃ r : Rectangle, r.width = w ∧ r.height = h ∧ r.time = s ∧
      ∀ n, (r.onMesh N n).base = ((x : ZMod (N*2^n)) * 2^n, (y : ZMod (N*2^n)) * 2^n) := by
  refine ⟨⟨(x : ZMod N).val, (y : ZMod N).val, w, h, s, hs⟩, rfl, rfl, rfl, fun n => ?_⟩
  exact Prod.ext (signed_coordinate N x n) (signed_coordinate N y n)

theorem reverse_trace (V : Config N) {x : Vertex N} (p : Path x x) :
    normalizedTrace (holonomy V (.rev p)) = normalizedTrace (holonomy V p) := by
  simp only [holonomy, normalizedTrace, ← unitary.star_eq_inv, unitary.coe_star,
    Quaternion.star_re]

/-- The loop value at the same flowed field for the four readings of
a contour split into two paths. The cut may be anywhere on the loop. -/
theorem contour (Φ : Flow N) (s : ℝ) (hs : 0 < s) (U : Config N)
    {x y : Vertex N} (p : Path x y) (q : Path y x) :
    let w := loopValue Φ ⟨x, .join p q, s, hs⟩ U
    loopValue Φ ⟨y, .join q p, s, hs⟩ U = w ∧
    loopValue Φ ⟨x, .rev (.join p q), s, hs⟩ U = w ∧
    loopValue Φ ⟨y, .rev (.join q p), s, hs⟩ U = w := by
  have h : normalizedTrace (holonomy (Φ s U) (.join q p)) =
      normalizedTrace (holonomy (Φ s U) (.join p q)) := by
    rw [holonomy, holonomy, normalizedTrace_mul_comm]
  exact ⟨h, reverse_trace .., (reverse_trace _ _).trans h⟩

end KS.Paper
