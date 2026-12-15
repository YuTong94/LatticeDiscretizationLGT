import KSRefinement.GaussianStep
import KSRefinement.PeriodicTrace

/-!
# Measure estimates along the constructed coefficient trajectory

Every allowed grouped step has a uniform log-density comparison.
Only the incoming and outgoing trial laws occur in this result.
-/
noncomputable section
namespace KS
open Tile Trial Flat Block Grid Filter Transport Rooted
open scoped Classical
set_option synthInstance.maxSize 1024
variable {N T : ℕ} [NeZero N] [NeZero T]
  {S : Schedule} {F : Interaction S} {c b ρ B q K D : ℝ} {γ : List Wilson.Rectangle}
  {v w : Jets} {μ ν : ℝ}


theorem Block.MatchedOrbit.steps (N T : ℕ) [NeZero N] [NeZero T]
    {hf : F.Regular} (H : MatchedOrbit hf)
    (hk : SufficientGroup S.c S.k) (hr : 0 < ρ) (hc : 0 < c) :
    ∃ (n : ℕ) (E : ℝ), ∀ j ≥ n, ∀ i, j < i → ∀ (m : ℕ) (w : ℝ),
      (m = 0 ∧ i < j+S.k ∧ w = preliminaryWidth (charts F hf) c) ∨
        (i = j+S.k ∧ w = c) →
      integrate N T i j m S.μ ρ F.atRatio w c E := by
  let Q := charts F hf
  let b := preliminaryWidth Q c
  have hb : c ≤ b := preliminaryWidth_ge Q hc
  have hy (k : ℕ) (hp : 0 < k) (hl : k ≤ S.k) : (Q k).Matches :=
    (Q k).matches_of_periodic hf (charts_adequate F hf k) (H.periodic hp hl)
  obtain ⟨l,L,hL,hl⟩ := assigned_steps N hf H.invariant hy hr hc
  obtain ⟨p,hp⟩ := preliminary_margin N Q hc
  obtain ⟨r,hg⟩ := repeated_margin N Q hc ((Q S.k).curvature_gain hf H.invariant hk)
  obtain ⟨P,hP,u,hu⟩ := physical_perturbation N F hf Q (charts_adequate F hf) hc
  obtain ⟨z,hz,e,he⟩ := common_shell N S.k (fun k => (Q k).P) hr hc hb
  obtain ⟨d,hd⟩ := eventually_atTop.mp ((width_radius N S.k (fun k => (Q k).R) b).and
    (width_radius N S.k (fun k => (Q k).R) c))
  obtain ⟨B,hB,hv⟩ := uniform_jet F hf
  obtain ⟨A,τ,ha,ht,ht',hA⟩ := Shell.canonical_fifth_order hz hP
  obtain ⟨s,hs⟩ := small_coupling N ρ ht
  refine ⟨l+p+r+u+e+d+s,groupedCost N T S.k ρ A 9 L B,?_⟩
  intro j hj i hij m w hw
  have hi : i ≤ j+S.k := by rcases hw with h|h <;> omega
  have hi' : i-j ≤ S.k := by omega
  have hi'' : i-j ∈ Set.Iic S.k := hi'
  have hm : m = 0 ∨ i-j = S.k := by rcases hw with h|h <;> omega
  have hw' : w = b ∨ w = c := hw.imp (fun h => h.2.2) And.right
  have hpos : 0 < w := hc.trans_le (hw'.elim (fun h => hb.trans_eq h.symm)
    (fun h => h.ge))
  have hM : MarginAndLocalization N T i j m (Q (i-j)) ρ w c L := by
    refine ⟨?_,hl j (by omega) i hij hi T m hm _ le_rfl⟩
    rcases hw with ⟨_,hi,rfl⟩|⟨rfl,rfl⟩
    · exact hp i j (by omega) hij.le hi T m
    exact hg j (by omega) T m
  obtain ⟨hE⟩ := (hM.step (hu j (by omega) _ hi' T m)).expansion hij.le hr hc hpos hz
    (he i j (by omega) hij.le hi' w hw') (H.invariant m)
  have hwR : 2*width N i w ≤ (Q (i-j)).R.σ^2 := by
    rcases hw' with rfl|rfl
    · exact (hd i (by omega)).1 _ hi''
    exact (hd i (by omega)).2 _ hi''
  exact (hE.step S.positive hr hwR ((hd j (by omega)).2 _ hi'')).integrate
    hA ha S.positive hr hL hB.le (hv _) hi (hs i (by omega)) ((hs j (by omega)).trans ht')

end KS
