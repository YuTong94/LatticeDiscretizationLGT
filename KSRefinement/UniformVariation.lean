import KSRefinement.NearFlat

/-!
# Uniform first variation bounds on a small box

The estimates hold on arbitrary bounded directions on the cover.
Translation reduces each estimate to the three outputs at the origin.
Compactness then allows one tolerance for all translates.
-/
noncomputable section
namespace KS.Flat
open Cover Axial Cube Filter Topology Finset

def relocate (k s : ℕ) (v : Site) (p : Variables) : Variables :=
  (Binary.translate v p.1, moveBy ((2^k:ℕ) • v) p.2.1, moveBy (s • v) p.2.2)

def Coherent (k s : ℕ) (F : Variables → Coordinates) :=
  ∀ v p, F (relocate k s v p) = moveBy v (F p)

def AtFlat (F : Variables → Coordinates) :=
  ∀ B, Axial.Regular 0 B → ∀ Y, ContinuousAt F (B,0,Y)

theorem atFlat_bound {F : Variables → Coordinates} (hc : AtFlat F) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ B, Axial.Regular 0 B → ∀ Y, InBox 1 Y →
      ∀ i : Fin 3, ‖F (B,0,Y) (0,i)‖ ≤ A := by
  let H (p : Links × Coordinates) (i : Fin 3) := F (p.1,0,p.2) (0,i)
  have h : ContinuousOn H ({B | Axial.Regular 0 B} ×ˢ {Y | InBox 1 Y}) := by
    rintro ⟨B,Y⟩ ⟨hb,_⟩
    apply ContinuousAt.continuousWithinAt
    apply continuousAt_pi.mpr
    intro i
    have hh : ContinuousAt (fun p : Links × Coordinates => (p.1,(0:Coordinates),p.2)) (B,Y) :=
      continuousAt_fst.prodMk (continuousAt_const.prodMk continuousAt_snd)
    have hg := (hc B hb Y).comp (f := fun p : Links × Coordinates => (p.1,0,p.2)) hh
    exact (continuous_apply (0,i)).continuousAt.comp hg
  obtain ⟨A,ha⟩ := (flat_compact.prod (box_compact 1)).exists_bound_of_continuousOn h
  exact ⟨|A|,abs_nonneg _,fun B hb Y hy i =>
    (norm_le_pi_norm (H (B,Y)) i).trans ((ha (B,Y) ⟨hb,hy⟩).trans (le_abs_self _))⟩

theorem variation_cont {X Y : Variables → Coordinates} (hx : Continuous X) (hy : Continuous Y)
    (hz : ∀ B Z, X (B,0,Z) = 0) (k : ℕ) :
    AtFlat (fun p => variation k p.1 (X p) (Y p)) := by
  intro B hb Z
  apply continuousAt_pi.mpr
  intro e
  apply continuousAt_pi.mpr
  intro i
  exact (Smooth.constraint_family (p := (B,0,Z)) continuous_fst hx hy hb (hz B Z) k e i).rate

theorem uniform_output {F : Variables → Coordinates} {k s : ℕ} {A ε : ℝ}
    (hc : AtFlat F) (hm : Coherent k s F)
    (ha : ∀ B, Axial.Regular 0 B → ∀ Y, InBox 1 Y → ∀ i : Fin 3, ‖F (B,0,Y) (0,i)‖ ≤ A)
    (hε : 0 < ε) :
    ∃ r : ℝ, 0 < r ∧ ∀ B X Y, Axial.Regular r B → InBox r X → InBox 1 Y →
      InBox (A+ε) (F (B,X,Y)) := by
  have h (B) (hb : Axial.Regular 0 B) (Y) (hy : InBox 1 Y) :
      ∀ᶠ p in 𝓝 ((B,0,Y) : Variables), ∀ i : Fin 3, ‖F p (0,i)‖ ≤ A+ε := by
    refine eventually_all.mpr fun i => ?_
    have ht : ContinuousAt (fun p => ‖F p (0,i)‖) (B,0,Y) :=
      ((continuous_apply (0,i)).continuousAt.comp (hc B hb Y)).norm
    exact (ht.eventually (gt_mem_nhds ((ha B hb Y hy i).trans_lt (lt_add_of_pos_right _ hε)))).mono
      fun _ hh => le_of_lt hh
  obtain ⟨r,hr,hg⟩ := uniform_near_flat h
  refine ⟨r,hr,?_⟩
  rintro B X Y hb hx hy ⟨v,i⟩
  have he : ‖F (relocate k s v (B,X,Y)) (0,i)‖ ≤ A+ε :=
    hg _ _ _ (translate_regular hb v) (hx.move _) (hy.move (s • v)) i
  simpa only [hm v (B,X,Y),moveBy,shift_apply,add_zero] using he

theorem uniform_zero {F : Variables → Coordinates} {k s : ℕ} {ε : ℝ}
    (hc : AtFlat F) (hm : Coherent k s F)
    (hz : ∀ B, Axial.Regular 0 B → ∀ Y, F (B,0,Y) = 0) (hε : 0 < ε) :
    ∃ r : ℝ, 0 < r ∧ ∀ B X Y, Axial.Regular r B → InBox r X → InBox 1 Y →
      InBox ε (F (B,X,Y)) := by
  simpa only [zero_add] using uniform_output (A := 0) hc hm
    (fun B hb Y _ i => by rw [hz B hb Y,Pi.zero_apply,norm_zero]) hε

end KS.Flat
