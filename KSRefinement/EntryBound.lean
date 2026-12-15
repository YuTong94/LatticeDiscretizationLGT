import KSRefinement.ParameterSites
import KSRefinement.InverseJet

/-!
# Entrywise bounds for a matrix depending on parameters

Products pay the size of the contracted index set. This loss is
admissible for subexponential estimates on increasing cubic periods.
-/
noncomputable section
namespace KS.Smooth
open Finset Decay Filter Topology
open scoped Matrix

variable {E F I J K : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {x : E} {n m : ℕ} {C D : ℝ}

theorem AtBound.total [Fintype I] {f : I → E → F} (h : ∀ i, AtBound n (f i) x C) :
    AtBound n (fun y => ∑ i, f i y) x (Fintype.card I * C) := by
  simpa only [sum_const,card_univ,nsmul_eq_mul] using
    AtBound.sum (u := f) (s := univ) (a := fun _ => C) (fun i _ => h i)

def productCost (n : ℕ) (d C D : ℝ) := d * (2^n * C * D)

theorem productCost_nonneg (n : ℕ) {d : ℝ} (hd : 0 ≤ d) (hc : 0 ≤ C) (he : 0 ≤ D) :
    0 ≤ productCost n d C D := by unfold productCost; positivity

theorem Subexponential.productCost {u v w : ℕ → ℝ}
    (hu : Subexponential u) (hv : Subexponential v) (hw : Subexponential w) (n : ℕ) :
    Subexponential (fun i => Smooth.productCost n (u i) (v i) (w i)) :=
  hu.mul (((Subexponential.const (by positivity : 0 ≤ (2:ℝ)^n)).mul hv).mul hw)

structure EntryBound (n : ℕ) (M : E → Matrix I J ℝ) (x : E) (C : ℝ) : Prop where
  nonneg : 0 ≤ C
  entry : ∀ i j, AtBound n (fun y => M y i j) x C

namespace EntryBound
variable {M N : E → Matrix I J ℝ}

theorem lower (h : EntryBound n M x C) (hm : m ≤ n) : EntryBound m M x C :=
  ⟨h.nonneg,fun i j => (h.entry i j).lower hm⟩

theorem mono (h : EntryBound n M x C) (hc : C ≤ D) : EntryBound n M x D :=
  ⟨h.nonneg.trans hc,fun i j => (h.entry i j).mono hc⟩

theorem congr (h : EntryBound n M x C) (he : N =ᶠ[𝓝 x] M) : EntryBound n N x C :=
  ⟨h.nonneg,fun i j => (h.entry i j).congr
    (he.mono fun _ hy => congrArg (fun A : Matrix I J ℝ => A i j) hy)⟩

theorem comp {f : F → Matrix I J ℝ} {g : E → F} (h : EntryBound n f (g x) C)
    (hg : AtBound n g x D) : EntryBound n (f ∘ g) x (AtBound.compCost n C D) :=
  ⟨AtBound.compCost_nonneg n h.nonneg D,fun i j => (h.entry i j).comp hg⟩

theorem transpose (h : EntryBound n M x C) : EntryBound n (fun y => (M y)ᵀ) x C :=
  ⟨h.nonneg,fun i j => h.entry j i⟩

theorem add (h : EntryBound n M x C) (h' : EntryBound n N x D) :
    EntryBound n (fun y => M y + N y) x (C+D) :=
  ⟨add_nonneg h.nonneg h'.nonneg,fun i j => (h.entry i j).add (h'.entry i j)⟩

theorem sub (h : EntryBound n M x C) (h' : EntryBound n N x D) :
    EntryBound n (fun y => M y - N y) x (C+D) :=
  ⟨add_nonneg h.nonneg h'.nonneg,fun i j => (h.entry i j).sub (h'.entry i j)⟩

theorem neg (h : EntryBound n M x C) : EntryBound n (fun y => -M y) x C :=
  ⟨h.nonneg,fun i j => (h.entry i j).neg⟩

theorem smul (h : EntryBound n M x C) (t : ℝ) :
    EntryBound n (fun y => t • M y) x (|t| * C) :=
  ⟨mul_nonneg (abs_nonneg _) h.nonneg,fun i j => (h.entry i j).smul t⟩

theorem unit [DecidableEq I] : EntryBound n (fun _ : E => (1 : Matrix I I ℝ)) x 1 := by
  refine ⟨zero_le_one,fun i j => AtBound.const ?_⟩
  rw [Matrix.one_apply]
  split <;> simp

theorem dir (h : EntryBound (n+1) M x C) {u : E} (hu : ‖u‖ ≤ 1) :
    EntryBound n (matDir M u) x C := ⟨h.nonneg,fun i j => (h.entry i j).fixedDir_le hu⟩

theorem mul [Fintype J] {R : E → Matrix J K ℝ} (h : EntryBound n M x C)
    (h' : EntryBound n R x D) :
    EntryBound n (fun y => M y * R y) x (productCost n (Fintype.card J) C D) := by
  refine ⟨productCost_nonneg n (by positivity) h.nonneg h'.nonneg,fun i k => ?_⟩
  exact AtBound.total (f := fun j y => M y i j * R y j k)
    (fun j => (h.entry i j).mul (h'.entry j k))

theorem mulVec [Fintype I] [Fintype J] {v : E → J → ℝ} (h : EntryBound n M x C)
    (hv : AtBound n v x D) :
    AtBound n (fun y => M y *ᵥ v y) x (productCost n (Fintype.card J) C D) := by
  refine AtBound.pi (productCost_nonneg n (by positivity) h.nonneg hv.nonneg) fun i => ?_
  exact AtBound.total (f := fun j y => M y i j * v y j)
    (fun j => (h.entry i j).mul (hv.proj j))

end EntryBound

end KS.Smooth
