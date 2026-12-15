import KSRefinement.SlabTestSeries

/-!
# Parametrices and cutoff estimates through arbitrary order

The existing local error interface records the interior rate as a multiple
of G (Gt)^4. At fixed terminal time we express the exact order-J rate in
these units. The equality below is used in both directions, with no loss.
-/
noncomputable section
namespace KS.Microscopic
open Wilson Energy Real MeasureTheory Function Filter Topology Finset Cube Set Metric
open Hamiltonian Hamiltonian.Poly
open scoped Classical ENNReal NNReal
set_option synthInstance.maxSize 2048
variable {N : ℕ} [NeZero N] {G a c t r d R C : ℝ}

variable {δ b K D : ℝ} {J : ℕ}

namespace WKB
variable {W V U : Config N}

namespace Fields
variable {P : Fields N}

variable {A : ℝ → Config N → ℝ} {Y : ℕ → ℝ → Config N → ℝ}

def scaledError (J : ℕ) (D z : ℝ) := Slab.residualConstant J (loss D) * z^J / z^4

theorem scaledError_rate (J : ℕ) (D : ℝ) (hg : 0 < G) (ht : 0 < t) :
    scaledError J D (G*t) * G * (G*t)^4 =
      Slab.residualConstant J (loss D) * G * (G*t)^J := by
  unfold scaledError
  field_simp
  ring

theorem Bounds.correction_at_order (H : P.Bounds V J D d (t/a) A Y)
    (w : Collar.Width d b r δ) (hg : 0 < G) (ha : 0 < a) (hd : 0 ≤ D)
    (ht₀ : 0 < t) (ht : G*t ≤ 1) (hc : D*(t/a)^2 + ((J:ℝ)+1)*D*(G*t) ≤ δ) :
    Collar.Correction d b δ G a t (scaledError J D (G*t)) (((J:ℝ)+2)*D) V
      (P.correction J G a) (fun s W => rate J (G*a) A Y (s/a) W / a) := by
  have hs {s : ℝ} (hs : s ∈ Ioo 0 t) : s/a ∈ Ioo 0 (t/a) :=
    ⟨div_pos hs.1 ha,(div_lt_div_iff_of_pos_right ha).mpr hs.2⟩
  refine ⟨H.cont G a,H.zero G a,H.clock d hg ha,?_,?_,?_⟩
  · intro s h W hn
    rw [P.identity _ _ _ _ ha,scaledError_rate J D hg ht₀]
    have hL := H.estimates _ (hs h) W (w.mem hn)
    exact interior (H.phase.spatial _) (fun i hi => (H.coeff i hi).spatial _)
      hg ha (loss_nonneg hd) (hs h).1 (hs h).2.le ht
      (H.transport _ (hs h) W (w.mem hn)) (hL.localBounds hd (hs h).1 _ _) _
  · intro s h W hn e j
    rw [P.identity _ _ _ _ ha]
    have he : G*a*(s/a) = G*s := by field_simp; ring
    have hl : G*a*(s/a) ≤ 1 :=
      he.trans_le ((mul_le_mul_of_nonneg_left h.2.le hg.le).trans ht)
    have hh := (H.estimates _ (hs h) W (w.mem hn)).gradient (H.phase.spatial _)
      (fun i hi => (H.coeff i hi).spatial _) hd (mul_pos hg ha) (hs h).1 hl
      (Collar.normLog N d (G*a) (s/a)) e j
    rw [he] at hh
    exact hh
  intro s h W hn e Z hz
  exact (H.osc _ (hs h)).change ha hg hd h ht hc
    (w.mem hn) e Z (w.mem hz)

def parametrix (J : ℕ) (d G a c : ℝ) (P : Config N → Fields N) : SlabKernel N :=
  Collar.terminalKernel d G (a*c) fun V => (P V).correction J G a

theorem test_at_order (h : LinkBox d) (w : Collar.Width d b r δ) (hg : 0 < G) (ha : 0 < a)
    (hd : 0 ≤ D) (hk : 0 ≤ K) (hK : Collar.Bounded b K)
    (hc₀ : 0 < c) (ht : G*(a*c) ≤ 1) (hc : D*c^2 + ((J:ℝ)+1)*D*(G*(a*c)) ≤ δ)
    {P : Config N → Fields N} (H : ∀ V, ∃ A Y, (P V).Bounds V J D d c A Y) :
    SlabTest G a c r (scaledError J D (G*(a*c)))
      (Collar.price G K (((J:ℝ)+2)*D) δ) δ r (parametrix J d G a c P) := by
  refine Collar.slab h w hg (by positivity) hk hK ?_
  intro V
  obtain ⟨A,Y,hy⟩ := H V
  have he : a*c/a = c := by field_simp
  refine ⟨_,Bounds.correction_at_order (P := P V) (A := A) (Y := Y) ?_ w hg ha hd (mul_pos ha hc₀) ht ?_⟩
  · rw [he]; exact hy
  · rwa [he]

theorem parametrix_log (J : ℕ) (P : Config N → Fields N) (ha : 0 < a) (d G c : ℝ) (V W : Config N) :
    log (parametrix J d G a c P V W) = value J d (G*a) ((P V).action V) ((P V).coeff V) c W := by
  unfold parametrix Collar.terminalKernel
  simp only [Real.log_exp,(P V).identity _ _ _ _ ha,show a*c/a = c by field_simp]

@[simp] theorem parametrix_four (d G c : ℝ) (P : Config N → Fields N) :
    parametrix 4 d G a c P = kernel d G a c P := rfl

end Fields
end WKB
end KS.Microscopic
