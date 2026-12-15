import KSRefinement.SliceOverlap
import KSRefinement.TiltPotentialSlope

/-!
# Drawing the retained fine links in tree gauge

Use the trial weight averaged over the tree. The chosen normalization
of the fiber cancels when passing to a probability measure.
-/
noncomputable section
namespace KS.Tile.ShellChart
open KS.Flat KS.Axial KS.Grid Decay Filter Topology Trial Block Cube Wilson
open scoped Classical NNReal
set_option synthInstance.maxSize 2048
variable {S : Schedule} {A : Interaction S} {N T k m : ℕ} [NeZero N] [NeZero T]
  {U W : SpaceTime N T} {x : Source N T k → ℝ} {g : Frame} (Q : ShellChart A k)

open Shell MeasureTheory ProbabilityTheory Reconstruction Real
variable {b t c z D δ ε : ℝ}

def freeLaw (m : ℕ) (U : SpaceTime N T) (b t : ℝ) :=
  Q.R.freeLaw (readB U) (trialFree N T k S.μ t (A.atRatio m)) b t (Q.minimum m U)

def reconstruct (m : ℕ) (U : SpaceTime N T) :=
  linksAt (freeReference k (readB U)) ∘ Q.free m U

structure Window (m : ℕ) (U : SpaceTime N T) (b t c z δ ε : ℝ) : Prop where
  scales : TrimBounds Q.R Q.d δ ε Q.P.ω (2*Q.d.inverse*Shell.radius z t) Q.P.u
  pos : 0 < δ
  coarse : 2*c ≤ δ^2
  fine : 2*b = ε^2
  support : U ∈ Trial.support _ _ c
  margin : Q.margin m U ε
  image : Shell.radius z t ≤ Q.d.image
  normal : Q.R.C*z ≤ Q.P.ω

theorem physical_overlap (hs : ColorInvariant S.μ (A.atRatio m)) (ht : 0 < t) (hz : 0 < z)
    (h : Q.Window m U b t c z δ ε) (hv : Q.bounded m U D) :
    ∃ s a : Set (Source N T k → ℝ),
      Overlap (Q.freeLaw m U b t) t.toNNReal
        (Shell.potential (Q.tilt m U) 5 t.toNNReal) s a (Q.reconstruct m U) ∧
      Shell.box _ (Shell.radius z t) ⊆ s ∧ Shell.box _ z ⊆ a := by
  have he := readB_mem h.support
  have hf := Q.center_valid m h.scales.coarse h.scales.tolerance
    (Cube.belongs h.pos h.coarse h.support)
  let F := fun v : SpaceTime (N*2^k) (T*2^k) => exp (-Trial.action S.μ t v (A.atRatio m))
  have hF : Continuous F := (Trial.action_continuous S.positive t _).neg.rexp
  exact h.scales.overlap h.coarse he h.fine hf h.margin (treeWeight_continuous _ hF)
    (treeWeight_pos _ hF (fun _ => exp_pos _)) ht hz h.image h.normal hv
    (fun _ hy => h.scales.exact h.coarse he h.fine.le A m ht hs hf hy)

def Draw (m : ℕ) (U : SpaceTime N T) (b t z Δ : ℝ) :=
  0 < (Q.freeLaw m U b t).real Set.univ ∧
    ∃ F : Row (Source N T k) → Row (Source N T k), Measurable F ∧
      Comparison.tv (cond (Q.freeLaw m U b t) Set.univ)
        ((normals _).map (Q.reconstruct m U ∘ F)) ≤ clipFee (Source N T k) z t ∧
      (∀ x, ‖F x - √t • x‖ ≤ Δ) ∧
      ∀ x ∈ Shell.box _ (Shell.cutoff z t), F x ∈ Shell.box _ (Shell.radius z t)

theorem physical_draw (hA : A.Regular) (ha : Q.R.Adequate) (hz : 0 < z) :
    ∃ d₀ τ L η : ℝ, 0 < d₀ ∧ 0 < τ ∧ 0 ≤ L ∧ 0 < η ∧
      ∀ N T, ∀ [NeZero N] [NeZero T], ∀ m, ColorInvariant S.μ (A.atRatio m) →
      ∀ (U : SpaceTime N T) d, 0 ≤ d → d ≤ d₀ → (∀ e, gap (lift U e) ≤ d) →
      ∀ b t c δ ε, 0 < t → t ≤ τ → Q.Window m U b t c z δ ε →
      ∀ R : ℝ, 0 ≤ R → Box.Fits N T R →
      Q.Draw m U b t z (L*(d + exp (-η*R) + Shell.radius z t)*t) := by
  obtain ⟨a,τ,L,η,ha',hτ,hL,hη,h⟩ := Q.chart_draw hA ha hz
  obtain ⟨s,M,hs,_,hv⟩ := Q.uniform_perturbation hA ha
  refine ⟨min a (s/4),τ,L,η,by positivity,hτ,hL,hη,?_⟩
  intro N T _ _ m hcolor U d hd hd' hu b t c δ ε ht ht' hw R hR hr
  obtain ⟨hd₁,hd₂⟩ := le_min_iff.mp hd'
  obtain ⟨S,B,ho,hi,hj⟩ := Q.physical_overlap hcolor ht hz hw
    (hv N T m U ((chord_regular hu).weaken (by linarith)))
  have he := Real.coe_toNNReal t ht.le
  have he' := h N T m hcolor U d hd hd₁ hu t.toNNReal (Real.toNNReal_pos.mpr ht).ne'
    (he.trans_le ht') R hR hr _ _ _ _ _ _ ho (by rwa [he]) hj
  rw [he] at he'
  obtain ⟨hpos,F,hf,htv,hdiff,hb⟩ := he'
  exact ⟨hpos,F,hf,htv,hdiff,fun x hx => (hb x hx).1⟩

variable {i j : ℕ} {ρ : ℝ}

theorem step_window (Q : ShellChart A (i-j)) {U : States N T j}
    (hc : 0 < c) (hb : 0 < b) (ha : Q.P.Fits N i j ρ b c z)
    (hu : U ∈ Trial.support _ _ (width N j c))
    (hx : Q.margin m U (chordScale N i b)) :
    Q.Window m U (width N i b) (localCoupling N ρ i) (width N j c) z
      (chordScale N j c) (chordScale N i b) :=
  ⟨ha.1,chordScale_pos N j hc,(chordScale_sq N j hc).le,chordScale_sq N i hb,hu,hx,ha.2.1,ha.2.2⟩

end KS.Tile.ShellChart
