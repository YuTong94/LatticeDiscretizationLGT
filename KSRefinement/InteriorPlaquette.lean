import KSRefinement.PlaquetteScale

/-!
# The plaquette estimate at the center of a tree patch

The leading coefficient uses only the angular Gaussian curl bound,
the conversion to chord distance and the cost of tapering. It does
not involve the radius or any interaction regularity constants.
-/
noncomputable section
namespace KS.Flat
open Axial Cube Cover Block Grid Real Filter Topology
open scoped Classical Matrix
set_option synthInstance.maxSize 1024

def plaquetteFactor (c : ℝ) (k : ℕ) :=
  3 * (Block.curlCost c * ((2:ℝ)^k)^(-2:ℝ)) * patchCurlCost

variable {S : Schedule} {D ε : ℝ}

theorem interior_plaquette (A : Interaction S) (hA : A.Regular) (k : ℕ)
    (hD : 0 < D) (he : 0 < ε) :
    ∃ K : ℕ, ∀ᶠ δ : ℝ in 𝓝[>] 0, ∀ N T, ∀ [NeZero N] [NeZero T],
      ∀ {m B} {x : Source N T k → ℝ} {p},
        Equilibrium A m B x p (D*δ) → Repeats N T B → Axial.Regular δ B →
        ∀ v : Site, TreePatch (anchorPos N T k v) K (8*K*δ) B → ∀ i j,
          gap (face (background N T k B x) v i j) ≤ (plaquetteFactor S.c k + ε)*δ := by
  obtain ⟨C,η,hc,hη,h⟩ := patch_comparison A hA k
  let P := D + 96*coordCost + 1
  have hh := coordCost_nonneg
  have hp : 0 < P := by unfold P; positivity
  obtain ⟨n,hn,t,ht,ht'⟩ := comparison_radius hη C P he
  obtain ⟨u,hu,hl⟩ := h t ht
  let K : ℕ := 4*n
  have hn' : (10:ℝ) ≤ n := by exact_mod_cast hn
  have hK : (K:ℝ) = 4*n := by unfold K; push_cast; rfl
  have hK' : (1:ℝ) ≤ K := by linarith only [hn',hK]
  have hP : P ≤ P*K := le_mul_of_one_le_right hp.le hK'
  refine ⟨K,?_⟩
  filter_upwards [patch_allowance K P hu he,self_mem_nhdsWithin] with δ hs hd
  have hδ : 0 < δ := hd
  intro N T _ _ m B x p ha hb hr v hv i j
  let z := anchorPos N T k v
  let V := taper z K B
  let d := P*K*δ
  have hpos : 0 < d := mul_pos (mul_pos hp (zero_lt_one.trans_le hK')) hδ
  have hpd : P*δ ≤ d := mul_le_mul_of_nonneg_right hP hδ.le
  have hd' : D*δ ≤ d := (mul_le_mul_of_nonneg_right
    (by unfold P; linarith only [hh] : D ≤ P) hδ.le).trans hpd
  have h1 : δ ≤ d := (le_mul_of_one_le_left hδ.le
    (by unfold P; linarith only [hD,hh] : 1 ≤ P)).trans hpd
  have h2 : 96*coordCost*K*δ ≤ d := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (by unfold P; linarith : 96*coordCost ≤ P)
      (Nat.cast_nonneg _)) hδ.le
  have hw : CutoffPatch z K δ d B V := hv.cutoff hK' hδ.le hb hr hs.chord hs.angle hs.cost h2
  have h3 : MatchAt z 2 B V :=
    hw.matchOn.shrink (by rw [dist_self]; linarith only [hK,hn'])
  let G := gaussLift (2^m) k S.c (coarseAngles N T V)
  let E := C*(t+exp (-η*(n:ℝ)))*d
  have hf (a) (ha' : dist (finePos N T k a) z ≤ 1) :
      |(absoluteField V x-G) a| ≤ E := by
    apply hl N T (ha.weaken hd') hw.repeats hpos hs.tolerance (Nat.cast_nonneg n)
      (hr.weaken h1) hw.regular hw.links a
    exact hw.matchOn.shrink (by linarith only [ha',hn',hK])
  have hg := gaussLift_curvature S.short.1 (by positivity : 0 < (2:ℕ)^m) k
    (coarseAngles N T V) (mul_nonneg patchCurlCost_pos.le hδ.le) hw.input
  have hq := patch_plaquette hw.repeats v h3 (by unfold E; positivity : 0 ≤ E) hf hg
    (ha.size.trans hd') hw.links hs.chart i j
  have he' : 12*E ≤ ε/2*δ := by
    rw [← hK] at ht'
    exact (le_of_eq (by unfold E d; ring)).trans (mul_le_mul_of_nonneg_right ht' hδ.le)
  apply hq.trans
  unfold plaquetteFactor
  change 3*(_+4*Axial.logCost*(4*(4*(P*K*δ)))^2) ≤ _
  have hv' := add_le_add he' hs.error
  refine le_trans (le_of_eq ?_) ((add_le_add_right hv' (plaquetteFactor S.c k * δ)).trans_eq ?_)
  · unfold plaquetteFactor
    ring
  · unfold plaquetteFactor
    ring

end KS.Flat
