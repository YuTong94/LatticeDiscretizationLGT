import KSRefinement.CollarDensity

/-!
# A single-slab test from a smooth correction in angular coordinates
-/
noncomputable section
namespace KS.Microscopic
open Wilson Energy Real MeasureTheory Function Filter Topology Finset Cube Set Metric
open Hamiltonian Hamiltonian.Poly
open scoped Classical ENNReal NNReal
set_option synthInstance.maxSize 2048
variable {N : ℕ} [NeZero N] {G a c t r d R C : ℝ}

variable {f g : Config N → ℝ} {e : Link N} {j : Fin 3}

namespace Collar
variable {b δ K D s : ℝ} {B : ℝ → Angular N → ℝ} {V U W : Config N}

structure Correction (d b δ G a t C D : ℝ) (V : Config N)
    (B : ℝ → Angular N → ℝ) (Y : ℝ → Config N → ℝ) : Prop where
  cont : Continuous (uncurry B)
  origin : B 0 0 = 0
  time : LogTime (candidate d G V B) Y
  bulk : ∀ s ∈ Ioo 0 t, ∀ W, Near b V W →
    |logarithmic G a (candidate d G V B s) (Y s) W| ≤ (Micro.edges N:ℝ) * (C*G*(G*t)^4)
  gradient : ∀ s ∈ Ioo 0 t, ∀ W, Near b V W → ∀ e j,
    |diff e j (candidate d G V B s) W| ≤ D/(G*s)
  change : ∀ s ∈ Ioo 0 t, ∀ W, Near b V W → ∀ e Z, Near b V (Bond.take e W Z) →
    B s (velocity V W) - B s (velocity V (Bond.take e W Z)) ≤ δ/(G*s)

theorem test (h : LinkBox d) (w : Width d b r δ) (hg : 0 < G) (hD : 0 ≤ D)
    (hk : 0 ≤ K) (hK : Bounded b K) {Y : ℝ → Config N → ℝ}
    (H : Correction d b δ G a t C D V B Y) (hU : ∀ x i, Micro.localCost V U x i < r) :
    Nonempty (Approximation G a t U V (exp (candidate d G V B t U)) C (price G K D δ) δ r) := by
  refine H.time.build (regular b V) G a (initial w h hg H.cont H.origin H.time)
    (nonneg b V) (one w.pos V U ?_) (fun s hs W hn =>
      H.bulk s hs W (near_of_ne w.pos hn)) ?_
  · intro l
    rw [cost_relative]
    linarith only [hU l.1 l.2,w.radius,w.small]
  intro s hs e W Z hz
  have hZ : Axial.cost (relative V Z e) ≤ 4*r := by
    rw [cost_relative]
    exact (Micro.q_triangle _ (U e.1 e.2) _).trans
      (by change Micro.q _ _ ≤ _ at hz
          have hh : Micro.q (V e.1 e.2) (U e.1 e.2) < r := hU _ _
          linarith only [hh,hz])
  have ht := mul_pos hg hs.1
  refine compare hg w hk hK hD ht V W Z e hZ ?_
  exact fun hn ha => ⟨H.gradient s hs W hn e,
    gain w V W Z e ht hn ha hZ (H.change s hs W hn e Z (w.repair hn hZ))⟩

def terminalKernel (d G t : ℝ) (B : Config N → ℝ → Angular N → ℝ) : SlabKernel N :=
  fun V U => exp (candidate d G V (B V) t U)

theorem slab {u : ℝ} (h : LinkBox d) (w : Width d b r δ) (hg : 0 < G) (hD : 0 ≤ D)
    (hk : 0 ≤ K) (hK : Bounded b K)
    {B : Config N → ℝ → Angular N → ℝ}
    (H : ∀ V, ∃ Y, Correction d b δ G a (a*u) C D V (B V) Y) :
    SlabTest G a u r C (price G K D δ) δ r (terminalKernel d G (a*u) B) := by
  intro V U hU
  obtain ⟨Y,hY⟩ := H V
  exact test h w hg hD hk hK hY hU

end Collar
end KS.Microscopic
