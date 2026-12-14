import KSRefinement.LinkTransport

/-!
# Independence of exact side transports under dyadic subdivision

Rebasing the solution of the quaternion transport equation at each vertex
gives a solution on the next edge. Uniqueness identifies it with the exact
link. The consecutive group factors then cancel, including on contours
that wind around the torus.
-/

noncomputable section
namespace KS.FlowTransfer
open Wilson Set

variable {L r t : ℝ} {A : ℝ → Quaternion ℝ} {u v : SU2}

theorem Transport.unique (p : Transport r A u) (q : Transport r A v) (hr : 0 ≤ r) :
    u = v := by
  have h := p.chord_le (Z := 0) q hr (by intros; simp)
  rw [mul_zero, chord, norm_le_zero_iff, sub_eq_zero] at h
  exact Subtype.ext h

/-- Restrict to a subinterval and normalize its starting value to one. -/
def Transport.segment (p : Transport L A u) (ht : 0 ≤ t) (he : t + r ≤ L) :
    Transport r (fun s => A (t+s)) ((p.path t)⁻¹ * p.path (t+r)) where
  path s := (p.path t)⁻¹ * p.path (t+s)
  start := by simp
  finish := rfl
  skew s hs := p.skew _ ⟨add_nonneg ht hs.1, (add_le_add le_rfl hs.2).trans he⟩
  ode s hs := by
    have hm : MapsTo (fun w => t+w) (Icc 0 r) (Icc 0 L) :=
      fun _ hw => ⟨add_nonneg ht hw.1, (add_le_add le_rfl hw.2).trans he⟩
    have hd : HasDerivWithinAt (fun w => t+w) 1 (Icc 0 r) s :=
      ((hasDerivAt_id' s).const_add t).hasDerivWithinAt
    have h := (p.ode _ (hm hs)).scomp s hd hm
    rw [one_smul] at h
    have h' := h.const_mul (((p.path t)⁻¹ : SU2) : Quaternion ℝ)
    rw [← mul_assoc] at h'
    exact h'

/-- An oriented continuum side, with its physical generator and endpoint. -/
structure SideData (L : ℝ) where
  A : ℝ → Quaternion ℝ
  value : SU2
  curve : Transport L A value

variable {n : ℕ} {U : Config n} {x : Vertex n} {i : Fin 2} {k : ℕ}

def Subdivides (s : SideData L) (U : Config n) (x : Vertex n) (i : Fin 2)
    (k : ℕ) (r : ℝ) : Prop :=
  ∀ l < k, Nonempty (Transport r (fun t => s.A (l*r+t)) (U (x + l • axis i) i))

theorem Subdivides.side_eq {s : SideData L} (h : Subdivides s U x i k r)
    (hr : 0 ≤ r) (hl : k*r = L) : side U x i k = s.value := by
  have aux (l : ℕ) (h₀ : l ≤ k) : side U x i l = s.curve.path (l*r) := by
    induction l with
    | zero => simp [side_zero, s.curve.start]
    | succ l ih =>
      have he : (l:ℝ)*r+r ≤ L := by
        have hh := mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ) |>.mpr h₀) hr
        rw [Nat.cast_succ, add_mul, one_mul, hl] at hh
        exact hh
      obtain ⟨e⟩ := h l h₀
      have hu := e.unique (s.curve.segment (by positivity) he) hr
      rw [side_succ, ih (Nat.le_of_succ_le h₀), hu, mul_inv_cancel_left,
        Nat.cast_succ, add_mul, one_mul]
  rw [aux k le_rfl, hl, s.curve.finish]

/-- Four physical curves, oriented as in the definition of sides. -/
structure Contour (γ : Rectangle) (a : ℝ) where
  bottom : SideData (γ.width*a)
  right : SideData (γ.height*a)
  left : SideData (γ.height*a)
  top : SideData (γ.width*a)

variable {N m j : ℕ} {γ : Rectangle} {a Z W : ℝ} {c : Contour γ a}

structure OnMesh (c : Contour γ a) (N j : ℕ) (V : Config (N * 2^j)) : Prop where
  bottom : Subdivides c.bottom V (base N j γ) 0 (γ.width*2^j) (a/2^j)
  right : Subdivides c.right V (base N j γ + (γ.width*2^j) • axis 0) 1 (γ.height*2^j) (a/2^j)
  left : Subdivides c.left V (base N j γ) 1 (γ.height*2^j) (a/2^j)
  top : Subdivides c.top V (base N j γ + (γ.height*2^j) • axis 1) 0 (γ.width*2^j) (a/2^j)

theorem OnMesh.sides_eq {V : Config (N * 2^j)} (h : OnMesh c N j V) (ha : 0 ≤ a) :
    exactSides N j γ V = (c.bottom.value, c.right.value, c.left.value, c.top.value) := by
  have hr : 0 ≤ a/2^j := by positivity
  have hl (k : ℕ) : ((k*2^j:ℕ):ℝ)*(a/2^j) = k*a := by
    push_cast
    field_simp
    ring
  unfold exactSides sides
  rw [h.bottom.side_eq hr (hl _), h.right.side_eq hr (hl _), h.left.side_eq hr (hl _),
    h.top.side_eq hr (hl _)]

/-- The two grids use the same continuum generators along each physical
side. Their exact reference products therefore coincide. -/
def Reference.ofContour {Φ : Flow (N * 2^m)} {Ψ : Flow (N * 2^j)}
    {X : Config (N * 2^m)} {Y : Config (N * 2^j)}
    (p : Sampled Φ X γ (a/2^m) Z W) (q : Sampled Ψ Y γ (a/2^j) Z W)
    (ha : 0 ≤ a) (hp : OnMesh c N m p.reference) (hq : OnMesh c N j q.reference) :
    Reference Φ Ψ X Y γ a Z W where
  left := p
  right := q
  sides_eq := (hp.sides_eq ha).trans (hq.sides_eq ha).symm

end KS.FlowTransfer
