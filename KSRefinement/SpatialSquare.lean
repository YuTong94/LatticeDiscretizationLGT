import KSRefinement.SpatialTransport

/-!
# The spatial energy plaquette as a four-link word

Under either spatial reflection the base moves to the lower corner
of the reflected square. Conjugation and inversion leave its cost
unchanged.
-/

noncomputable section
namespace KS.Torus
open Wilson Energy Grid Axial

variable {N T : ℕ} (P : Plane)

def square (x : Vertex N) (U : Config N) := holonomy U (rectangle x 1 1)

theorem square_eq (x : Vertex N) (U : Config N) :
    square x U = U x 0 * U (x+axis 0) 1 * (U (x+axis 1) 0)⁻¹ * (U x 1)⁻¹ := by
  simp only [square,FlowTransfer.rectangle_sides,FlowTransfer.closeSides,FlowTransfer.sides,
    FlowTransfer.side_succ _ _ _ 0,FlowTransfer.side_zero,zero_smul,add_zero,one_mul,
    one_smul,mul_inv_rev,mul_assoc]

variable [NeZero N] [NeZero T] (hd : P.dir ≠ 0) (h : EvenSizes N T)

theorem square_mirror (x : Vertex N) (U : Config N) :
    cost (square x ((spatialMirror P hd h).θ U)) = cost (square (loc P 1 x) U) := by
  rcases (show P.dir = 1 ∨ P.dir = 2 by omega) with he|he
  · have h₀ : (0:Fin 2).succ = P.dir := he.symm
    have h₁ : (1:Fin 2).succ ≠ P.dir := by rw [he]; decide
    obtain ⟨hₓ,hᵧ⟩ := loc_parallel P x 0 h₀
    let g := (U (loc P 1 x) 0)⁻¹
    have hh : square x ((spatialMirror P hd h).θ U) =
        g * (square (loc P 1 x) U)⁻¹ * g⁻¹ := by
      simp only [square_eq,spatial_apply,ite_eq_left h₀,ite_eq_right h₁,hₓ,hᵧ,loc_transverse P _ _ _ h₁,g]
      group
    rw [hh,cost_conj,cost_inv]
  have h₀ : (0:Fin 2).succ ≠ P.dir := by rw [he]; decide
  have h₁ : (1:Fin 2).succ = P.dir := he.symm
  obtain ⟨hₓ,hᵧ⟩ := loc_parallel P x 1 h₁
  let g := (U (loc P 1 x) 1)⁻¹
  have hh : square x ((spatialMirror P hd h).θ U) =
      g * (square (loc P 1 x) U)⁻¹ * g⁻¹ := by
    simp only [square_eq,spatial_apply,ite_eq_right h₀,ite_eq_left h₁,hₓ,hᵧ,loc_transverse P _ _ _ h₀,g]
    group
  rw [hh,cost_conj,cost_inv]

omit [NeZero N] [NeZero T] in
theorem base_link {x : Vertex N} (hx : side P ((0 : ZMod T),x) = true) (i : Fin 2) :
    spatialSide P T (x,i) := by
  change inside P _
  simp only [inside]
  split
  · exact hx
  exact Or.inl hx

include h in
theorem far_link {x : Vertex N} (hx : side P ((0 : ZMod T),x) = true) (i j : Fin 2)
    (hi : i ≠ j) : spatialSide P T (x+axis j,i) := by
  simp only [spatialSide,inside]
  split
  next he =>
    have hn : j.succ ≠ P.dir := fun hh => hi (Fin.succ_injective _ (he.trans hh.symm))
    rw [← next_space,next_color P h _ hn]
    exact hx
  rw [← next_space]
  exact closed_next P h _ hx _

theorem square_local {x : Vertex N} (hx : side P ((0 : ZMod T),x) = true)
    (U V : Config N) (hr : (spatialMirror P hd h).rel U V) : square x U = square x V := by
  have hu := (spatial_rel P hd h _ _).mp hr
  rw [square_eq,square_eq,hu _ _ (base_link P hx 0),hu _ _ (base_link P hx 1),
    hu _ _ (far_link P h hx 1 0 (by decide)),hu _ _ (far_link P h hx 0 1 (by decide))]

end KS.Torus
