import KSRefinement.CubePeriod
import KSRefinement.TrialContinuity

/-!
# The tree transporter depends only on tree links

The coordinate path to a vertex never uses the last outward edge of
a segment. In particular it never sees a link on a crossing face.
-/
noncomputable section
namespace KS.Cube
open Axial Cover Grid

def Tree (s : ℕ) (e : Edge) := ¬crosses s e.1 e.2 ∧ onTree (offset s e.1,e.2)
def Fixed (s : ℕ) (U : Links) := ∀ e, Tree s e → U e = 1

variable {s N T : ℕ}

theorem tree_period (hs : 0 < s) {x y : Site}
    (h : project (N*s) (T*s) x = project (N*s) (T*s) y) (i : Fin 3) :
    Tree s (x,i) ↔ Tree s (y,i) := by
  simp only [Tree,crosses,(split hs h).2]

theorem tree_fixed (hs : 0 < s) (U : Links) : Fixed s (fixed s U) :=
  fun _ h => fixed_tree hs U h.1 h.2

theorem off_range (hs : 0 < s) (x : Site) (i : Fin 3) :
    0 ≤ offset s x i ∧ offset s x i < (s:ℤ) :=
  ⟨Int.emod_nonneg _ (by omega),Int.emod_lt_of_pos _ (by omega)⟩

theorem point_inside (z : Site) {a b c : ℤ}
    (ha : 0 ≤ a ∧ a < s) (hb : 0 ≤ b ∧ b < s) (hc : 0 ≤ c ∧ c < s) :
    offset s (s • z + point a b c) = point a b c := by
  funext i
  have hh : 0 ≤ point a b c i ∧ point a b c i < s := by
    fin_cases i
    · exact ha
    · exact hb
    exact hc
  change (s • z i + point a b c i) % (s : ℤ) = _
  rw [nsmul_eq_mul]
  rw [add_comm,Int.add_mul_emod_self_left,Int.emod_eq_of_lt hh.1 hh.2]

theorem segment_lt {a b : ℤ} (ha : 0 ≤ a ∧ a < s) (hb : b ∈ segment a) :
    (0 ≤ b ∧ b < s) ∧ b + 1 < s := by
  simp only [Cover.segment,Finset.mem_Ico] at hb
  omega

theorem frame_congr (hs : 0 < s) {U V : Links}
    (he : ∀ e, Tree s e → U e = V e) : frame s U = frame s V := by
  funext x
  have ha := off_range hs x 0
  have hb := off_range hs x 1
  have hc := off_range hs x 2
  have hz : 0 ≤ (0:ℤ) ∧ (0:ℤ) < s := ⟨le_rfl,by omega⟩
  simp only [frame,origin,Axial.path]
  refine congrArg₂ (· * ·) (congrArg₂ (· * ·) ?_ ?_) ?_
  · apply walk_eq
    intro b h
    obtain ⟨hp,hl⟩ := segment_lt ha h
    apply he
    simp only [Tree,crosses,point_inside _ hp hz hz]
    exact ⟨ne_of_lt hl,.inr (.inr ⟨rfl,rfl,rfl⟩)⟩
  · apply walk_eq
    intro b h
    obtain ⟨hp,hl⟩ := segment_lt hb h
    apply he
    simp only [Tree,crosses,point_inside _ ha hp hz]
    exact ⟨ne_of_lt hl,.inr (.inl ⟨rfl,rfl⟩)⟩
  apply walk_eq
  intro b h
  obtain ⟨hp,hl⟩ := segment_lt hc h
  apply he
  simp only [Tree,crosses,point_inside _ ha hb hp]
  exact ⟨ne_of_lt hl,.inl rfl⟩

theorem frame_fixed (s : ℕ) (U : Links) : frame s (fixed s U) = 1 := by
  funext x
  rw [fixed,frame_gauge,origin,frame_anchor,one_mul,mul_inv_cancel]
  rfl

theorem fixed_eq (hs : 0 < s) {U : Links} (hu : Fixed s U) : fixed s U = U := by
  have h := frame_congr hs (U := U) (V := fixed s U)
    (fun e he => (hu e he).trans (tree_fixed hs U e he).symm)
  rw [frame_fixed] at h
  funext e
  simp [fixed,Axial.gauge,h]

theorem frame_cont (s : ℕ) : Continuous (frame s) :=
  continuous_pi fun _ => Axial.path_continuous _ _

theorem fixed_cont (s : ℕ) : Continuous (fixed s) := by
  refine continuous_pi fun e => ?_
  exact (((continuous_apply _).comp (frame_cont s)).mul (continuous_apply e)).mul
    ((continuous_apply _).comp (frame_cont s)).inv

end KS.Cube
