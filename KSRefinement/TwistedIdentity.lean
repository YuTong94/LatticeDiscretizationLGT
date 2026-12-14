import KSRefinement.TwistedSection

/-!
# The lifted directions invert the first variation at every flat connection
-/
noncomputable section
namespace KS.Flat
open Cover Axial Cube Wilson

theorem direct_varies (k : ℕ) (Y : Coordinates) :
    Binary.Varies (fun t : ℝ => realize (2^k) 1 (t • direct k Y))
      (fun e => embed (direct k Y e)) := by
  have h : (fun t : ℝ => realize (2^k) 1 (t • direct k Y)) =
      Binary.ray (fun e => embed (direct k Y e)) (fun e => embed_skew _) := by
    funext t e
    simp only [realize,reference_one,Pi.one_apply,mul_one,Pi.smul_apply]
    apply Subtype.ext
    rw [rotate_val,map_smul]
    rfl
  rw [h]
  exact Binary.ray_varies _ _

theorem direct_rate (k : ℕ) (Y : Coordinates) (e : Edge) :
    HasDerivAt (fun t : ℝ => constraint k 1 (t • direct k Y) e) (Y e) 0 := by
  apply hasDerivAt_pi.mpr
  intro i
  obtain ⟨W,hw,he⟩ := (direct_varies k Y).group_rate (componentL i).toLinearMap k
  have hh : (componentL i).toLinearMap ∘ (fun a => embed (direct k Y a)) =
      sectionMap k (fun a => Y a i) := by
    funext a
    change tangentCoord i (embed (direct k Y a)) = _
    rw [embed_coord]
    rfl
  rw [hh,raw_section] at he
  have h := angle_rate (hw e) i
  rw [show componentL i (W e) = Y e i from congrFun he e] at h
  simp only [constraint,Pi.one_apply,inv_one,mul_one]
  exact h

theorem twisted_rate {B : Links} (hb : Axial.Regular 0 B) (k : ℕ)
    (Y : Coordinates) (e : Edge) :
    HasDerivAt (fun t : ℝ => constraint k B (t • twisted k B Y) e) (Y e) 0 := by
  obtain ⟨g,hg⟩ := hb.trivialize
  have he (t : ℝ) : constraint k B (t • twisted k B Y) e =
      transportCL (g e.1)⁻¹ (constraint k 1 (t • direct k (action g Y)) e) := by
    have hh : action (g ∘ cell (2^k)) (t • twisted k B Y) = t • direct k (action g Y) := by
      rw [← twisted_pure hg]
      exact funext fun a => (transport_linear _).map_smul _ _
    rw [← hh, ← hg, constraint_action]
    exact (transport_left _ _).symm
  simp only [he]
  have h := (transportCL (g e.1)⁻¹).hasFDerivAt.comp_hasDerivAt 0 (direct_rate k (action g Y) e)
  rw [show transportCL (g e.1)⁻¹ (action g Y e) = Y e from transport_left _ _] at h
  exact h

end KS.Flat
