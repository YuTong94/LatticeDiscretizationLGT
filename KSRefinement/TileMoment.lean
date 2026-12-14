import KSRefinement.TileBalance
import KSRefinement.TrialLaw

/-!
# Regular contribution to a full dissemination, equation (R2)

The hypothesis is a single exponential moment at an earlier level.
The intervening block fields need not pass any regularity test.
Measurability, integration of the exponential, deterministic comparison
of energies, and compensation of the entropy cost are derived here.
-/

noncomputable section
namespace KS.Tile
open Real Chessboard Grid Binary Trial MeasureTheory

namespace Budget
variable (B : Budget)

def Large (q x : ℝ) :=
  ∀ (R : ℕ) (L Q : ℝ), L ≤ B.a * log (2+x) * R → 8*q*scale x * R ≤ Q →
    L - Q ≤ (R:ℝ) * (-4*(q*scale x))

theorem threshold {q : ℝ} (hq : 0 < q) : ∃ y, ∀ x ≥ y, B.Large q x :=
  moment_balance B.a q B.a_pos hq

end Budget
namespace Layout

variable {N T : ℕ} [NeZero N] [NeZero T] (L : Layout N T)

theorem continuous_W : Continuous (fun U : SpaceTime N T => W U) := by
  unfold W
  refine continuous_finset_sum _ (fun z _ => ?_)
  have h (i j) : Continuous (fun U : SpaceTime N T => Axial.cost (Axial.face (lift U) (site z) i j)) :=
    cost_continuous.comp ((face_continuous (site z) i j).comp continuous_lift)
  exact ((h 0 1).add (h 0 2)).add (h 1 2)

def E (n : ℕ) (U : States N T n) := W (endpoint N T n L.i U)

theorem exponential {n : ℕ} (μ : Measure (States N T n)) [IsFiniteMeasure μ] (r : ℝ) :
    Integrable (fun U => exp (r*L.E n U)) μ := by
  letI : BorelSpace (States N T L.i) := Trial.borel _ _
  have h : Continuous (fun U : States N T L.i => exp (r*W U)) :=
    (continuous_const.mul continuous_W).rexp
  exact (h.integrable_of_hasCompactSupport (μ := μ.map (endpoint N T n L.i))
    (HasCompactSupport.of_compactSpace _)).comp_measurable (measurable_endpoint _ _ _ _)

variable {n : ℕ} {μ : Measure (States N T n)} {G A : Set (States N T n)}
  {B : Budget} {M : Layout N T} {d q : ℝ}

def Moment (μ : Measure (States N T n)) (B : Budget) (G : Set (States N T n)) :=
  (∫ U in G, exp (B.rate*L.side * L.E n U) ∂μ) ≤ exp (B.Payment L.side (8*L.m))

theorem energy_le (h : L.i ≤ M.i) (hn : M.i ≤ n) (hk : M.i-L.i ≤ B.D) (U : States N T n) :
    L.E n U ≤ B.K * M.E n U := by
  unfold E
  rw [← endpoint_comp hn h]
  exact grouped_R1 h hk _

variable [IsFiniteMeasure μ]

def regularMoment (h : L.i ≤ M.i) (hn : M.i ≤ n) (hk : M.i-L.i ≤ B.D)
    (hM : M.Moment μ B G) (hs : A ⊆ G) (ha : MeasurableSet A)
    (a : Fin 8) (hf : A ⊆ allTiles (L.event n d a))
    (hd : B.cutoff * scale L.side / L.side ≤ d)
    (hq : q ≤ B.gain) (hl : B.Large q L.side) :
    RegularMoment μ A (8*L.m) (-4*(q*scale L.side)) where
  G := G
  subset := hs
  measurable := ha
  E := L.E n
  W := M.E n
  K := B.K
  pos := B.positive
  rate := B.rate * M.side
  nonneg := mul_nonneg B.hr.le M.side_pos.le
  threshold := d
  L := B.Payment M.side (8*M.m)
  energy U hu := L.energy n d a U (hf hu)
  curvature U _ := L.energy_le h hn hk U
  integrable := (M.exponential μ _).integrableOn
  moment := hM
  balance := hl _ _ _ (L.pay_le B h hk) (B.gain_le L.side_pos (L.side_mono h) hd hq _)

theorem R2 (h : L.i ≤ M.i) (hn : M.i ≤ n) (hk : M.i-L.i ≤ B.D)
    (hM : M.Moment μ B G) (hg : MeasurableSet G) (a : Fin 8)
    (hd : B.cutoff * scale L.side / L.side ≤ d)
    (hq : q ≤ B.gain) (hl : B.Large q L.side) :
    μ.real (allTiles (L.event n d a) ∩ G) ≤ exp (-4*(q*scale L.side)) ^ (8*L.m) :=
  (L.regularMoment h hn hk hM Set.inter_subset_right ((L.all_measurable _ _ _).inter hg)
    a Set.inter_subset_left hd hq hl).bound

end Layout
end KS.Tile
