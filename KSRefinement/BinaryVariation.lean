import KSRefinement.QuaternionJet
import KSRefinement.BinaryBlock

/-!
# Differentiating both conventions for the binary block map

No derivative of the vertex frame is dropped. In the centered rule
the terms from the two connectors cancel against the frame terms.
-/
noncomputable section
namespace KS.Binary
open Cover Axial
open Block (Offset average Tangent raw_tangent)
open Wilson

abbrev Variation := Edge → Q

def Varies (U : ℝ → Links) (A : Variation) :=
  ∀ e, Tangent (fun t => U t e) (A e)

def linear (A : Variation) (e : Edge) : Q :=
  average fun b => A (base e.1 b,e.2) + A (step (base e.1 b) e.2,e.2)

theorem walk_rate {u : ℝ → ℤ → SU2}
    (h : ∀ i, ∃ a, Tangent (fun t => u t i) a) (n : ℤ) :
    ∃ a, Tangent (fun t => walk n (u t)) a := by
  refine Int.inductionOn' n 0 ⟨0,Tangent.one⟩ ?_ ?_
  · rintro i _ ⟨a,ha⟩
    obtain ⟨b,hb⟩ := h i
    simp_rw [walk_succ]
    exact ⟨a+b,ha.mul hb⟩
  rintro i _ ⟨a,ha⟩
  obtain ⟨b,hb⟩ := h (i-1)
  simp_rw [walk_pred]
  exact ⟨a + -b,ha.mul hb.inv⟩

variable {U : ℝ → Links} {A : Variation}

theorem Varies.path (h : Varies U A) (z x : Site) :
    ∃ a, Tangent (fun t => Axial.path z (U t) x) a := by
  have aux (f : ℤ → Edge) (n : ℤ) : ∃ a,
      Tangent (fun t => walk n (fun i => U t (f i))) a :=
    walk_rate (u := fun t i => U t (f i)) (fun i => ⟨_,h (f i)⟩) n
  obtain ⟨a,ha⟩ := aux (fun i => (z + point i 0 0,0)) (x 0)
  obtain ⟨b,hb⟩ := aux (fun i => (z + point (x 0) i 0,1)) (x 1)
  obtain ⟨c,hc⟩ := aux (fun i => (z + point (x 0) (x 1) i,2)) (x 2)
  exact ⟨_,(ha.mul hb).mul hc⟩

theorem Varies.connectors (h : Varies U A) :
    ∃ C : Site → Offset → Q, ∀ z b, Tangent (fun t => connector (U t) z b) (C z b) := by
  choose C hC using fun z b => h.path (2 • z) (offset b)
  exact ⟨C,hC⟩

theorem average_add (a b : Offset → Q) :
    average (fun i => a i + b i) = average a + average b := by
  simp only [average,smul_add,Finset.sum_add_distrib]

theorem average_neg (a : Offset → Q) : average (fun i => -a i) = -average a := by
  simp only [average,smul_neg,Finset.sum_neg_distrib]

theorem Varies.raw_frame (h : Varies U A) :
    ∃ W : Site → Q, (∀ z, Tangent (fun t => frame (U t) z) (W z)) ∧
      Varies (fun t => raw (U t)) (fun e => W e.1 + linear A e - W (step e.1 e.2)) := by
  obtain ⟨C,hC⟩ := h.connectors
  refine ⟨fun z => average (C z),fun z => raw_tangent (hC z),fun e => ?_⟩
  let a := fun b => A (base e.1 b,e.2)
  let d := fun b => A (step (base e.1 b) e.2,e.2)
  have hw : ∀ b, Tangent (fun t => words (U t) e b)
      (C e.1 b + a b + d b + -C (step e.1 e.2) b) :=
    fun b => (((hC _ b).mul (h _)).mul (h _)).mul (hC _ b).inv
  have hr := raw_tangent (v := fun t => words (U t) e) hw
  simp only [average_add,average_neg] at hr
  change Tangent (fun t => Block.raw (words (U t) e))
    (average (C e.1) + average (fun b => a b + d b) - average (C (step e.1 e.2)))
  rw [average_add,sub_eq_add_neg,← add_assoc]
  exact hr

theorem Varies.centered (h : Varies U A) : Varies (fun t => Binary.centered (U t)) (linear A) := by
  obtain ⟨W,hW,hr⟩ := h.raw_frame
  intro e
  simp only [centered_raw,Axial.gauge,Pi.inv_apply,inv_inv]
  have h' := ((hW e.1).inv.mul (hr e)).mul (hW (step e.1 e.2))
  rw [show -W e.1 + (W e.1 + linear A e - W (step e.1 e.2)) + W (step e.1 e.2) =
     linear A e by abel] at h'
  exact h'

end KS.Binary
