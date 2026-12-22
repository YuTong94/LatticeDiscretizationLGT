import KSRefinement.TrialContinuity
import KSRefinement.Block

/-!
# The dyadic SU(2) map on the covering lattice

Each word is built out of the fine links. The raw map uses the straight
two-edge word on the singular set. Normalizing the connectors gives a
vertex transform of this same map, also at singularities when the fallback
is taken in the corresponding frame.
-/

noncomputable section
namespace KS.Binary
open Cover Axial
open Block (Offset Words center weight)

def delta (i : Fin 3) : ℤ := (i.val : ℤ) - 1

def offset (b : Offset) : Site := point (delta b.1) (delta b.2.1) (delta b.2.2)

@[simp] theorem offset_center : offset center = 0 := point_eta 0

def base (z : Site) (b : Offset) := 2 • z + offset b

def connector (U : Links) (z : Site) : Words := fun b => Axial.path (2 • z) U (offset b)

def first (U : Links) (e : Edge) : Words := fun b => U (base e.1 b,e.2)

def second (U : Links) (e : Edge) : Words := fun b => U (step (base e.1 b) e.2,e.2)

def words (U : Links) (e : Edge) : Words := fun b =>
  connector U e.1 b * first U e b * second U e b * (connector U (step e.1 e.2) b)⁻¹

def raw (U : Links) : Links := fun e => Block.raw (words U e)

def frame (U : Links) : Frame := fun z => Block.raw (connector U z)

def adjusted (U : Links) (z : Site) : Words := fun b => (frame U z)⁻¹ * connector U z b

def centered (U : Links) : Links := fun e =>
  Block.step (adjusted U e.1) (first U e) (second U e) (adjusted U (step e.1 e.2))

theorem base_step (z : Site) (i : Fin 3) (b : Offset) :
    step (step (base z b) i) i = base (step z i) b := by
  simp only [base,step,two_smul]
  abel

@[simp] theorem connector_center (U : Links) (z : Site) : connector U z center = 1 := by
  rw [connector,offset_center,path_zero]

theorem raw_singular {U : Links} {e : Edge} (h : Block.total (words U e) = 0) :
    raw U e = U (2 • e.1,e.2) * U (step (2 • e.1) e.2,e.2) := by
  rw [raw,Block.raw_singular h]
  simp [words,first,second,base]

def pull (g : Frame) : Frame := fun z => g (2 • z)

theorem words_gauge (g : Frame) (U : Links) (e : Edge) (b : Offset) :
    words (Axial.gauge g U) e b = pull g e.1 * words U e b * (pull g (step e.1 e.2))⁻¹ := by
  simp only [words,connector,path_gauge,first,second,Axial.gauge,pull,base_step]
  unfold base
  group

theorem raw_gauge (g : Frame) (U : Links) :
    raw (Axial.gauge g U) = Axial.gauge (pull g) (raw U) := by
  funext e
  simp only [raw,Axial.gauge,← Block.raw_gauge]
  exact congrArg Block.raw (funext (words_gauge g U e))

theorem centered_raw (U : Links) : centered U = Axial.gauge (frame U)⁻¹ (raw U) := by
  funext e
  simp only [centered,Block.step,adjusted,Axial.gauge,raw,Pi.inv_apply,← Block.raw_gauge]
  apply congrArg Block.raw
  funext b
  unfold words
  simp only [mul_inv_rev,inv_inv,mul_assoc]

theorem gauge_mul (g h : Frame) (U : Links) : Axial.gauge g (Axial.gauge h U) = Axial.gauge (g*h) U := by
  funext e
  simp [Axial.gauge,mul_assoc]

def child (g : Frame) (U : Links) := (frame (Axial.gauge g U))⁻¹ * pull g * frame U

theorem adjusted_gauge (g : Frame) (U : Links) (z : Site) (b : Offset) :
    adjusted (Axial.gauge g U) z b = child g U z * adjusted U z b * (g (base z b))⁻¹ := by
  simp only [adjusted,connector,path_gauge,base,child,Pi.mul_apply,Pi.inv_apply,pull]
  group

theorem centered_gauge (g : Frame) (U : Links) :
    centered (Axial.gauge g U) = Axial.gauge (child g U) (centered U) := by
  rw [centered_raw,centered_raw,raw_gauge,gauge_mul,gauge_mul]
  simp [child]

theorem raw_iterate (k : ℕ) (g : Frame) (U : Links) :
    raw^[k] (Axial.gauge g U) = Axial.gauge (pull^[k] g) (raw^[k] U) := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [Function.iterate_succ_apply',ih,raw_gauge]

theorem quotient (k : ℕ) (U : Links) :
    ∃ g, centered^[k] U = Axial.gauge g (raw^[k] U) := by
  induction k with
  | zero =>
    refine ⟨1,?_⟩
    funext e
    simp [Axial.gauge]
  | succ k ih =>
    obtain ⟨g,hg⟩ := ih
    refine ⟨(frame (centered^[k] U))⁻¹ * pull g,?_⟩
    rw [Function.iterate_succ_apply',centered_raw,← gauge_mul,
      Function.iterate_succ_apply',← raw_gauge,← hg]

theorem measurable_connector (z : Site) : Measurable (fun U => connector U z) :=
  measurable_pi_iff.mpr fun b => (path_continuous (2 • z) (offset b)).measurable

theorem measurable_raw : Measurable raw := by
  refine measurable_pi_iff.mpr fun e => ?_
  exact Block.measurable_step _ _ _ _ (measurable_connector e.1)
    (measurable_pi_iff.mpr fun b => measurable_pi_apply (base e.1 b,e.2))
    (measurable_pi_iff.mpr fun b => measurable_pi_apply (step (base e.1 b) e.2,e.2))
    (measurable_connector (step e.1 e.2))

theorem measurable_centered : Measurable centered := by
  have h (z : Site) : Measurable (fun U => frame U z) :=
    Block.measurable_raw.comp (measurable_connector z)
  refine measurable_pi_iff.mpr fun e => ?_
  simp only [centered_raw,Axial.gauge,Pi.inv_apply,inv_inv]
  exact ((h e.1).inv.mul (measurable_pi_iff.mp measurable_raw e)).mul (h (step e.1 e.2))

end KS.Binary
