import KSRefinement.ReferenceBlock

/-!
# Chord bound relative to the coarse reference field

The field is put in an anchor gauge only on a box around the selected
link. The reference at its other endpoint is controlled by a path of
length at most three times the side. No global small gauge is needed.
-/
noncomputable section
namespace KS.Cube
open Cover Axial
open Wilson (SU2)

def displacement (s : ℕ) (U B : Links) : Links :=
  fun e => fixed s U e * (reference s B e)⁻¹

def deviation (k : ℕ) (U : Links) := displacement (2^k) U (Binary.raw^[k] U)

theorem deviation_gauge (k : ℕ) (U : Links) (g : Frame) (e : Edge) :
    deviation k (Axial.gauge g U) e = g (origin (2^k) e.1) *
      deviation k U e * (g (origin (2^k) e.1))⁻¹ := by
  have he : Binary.pull^[k] g ∘ cell (2^k) = g ∘ origin (2^k) := by
    funext x
    exact Binary.pull_apply k _ _
  rw [deviation,displacement,fixed_gauge,Binary.raw_iterate,ref_gauge (by positivity),he]
  simp only [deviation,displacement,Axial.gauge,Function.comp_apply]
  group

theorem next_origin {s : ℕ} (hs : 0 < s) (x : Site) (i : Fin 3) :
    size (origin s (step x i) - origin s x) ≤ s := by
  unfold origin
  by_cases h : crosses s x i
  · rw [across hs h,step,smul_add,add_sub_cancel_left]
    exact (Block.size_smul s _).trans ((Nat.mul_le_mul_left _ (Binary.unit_le i)).trans_eq
      (Nat.mul_one _))
  rw [inside hs h,sub_self]
  simp [size]

theorem frame_bound {s : ℕ} {U : Links} {z x : Site} {L : ℝ} (hs : 0 < s)
    (hz : size (origin s x-z) ≤ s) (hl : 0 ≤ L)
    (h : ∀ e : Edge, size (e.1-z) ≤ 3*s → gap (U e) ≤ L) :
    gap (frame s U x) ≤ 3*s*L := by
  have hn : NearLinks U (origin s x) s L := by
    intro y hy i
    apply h
    change size (origin s x + y - z) ≤ 3*s
    rw [show origin s x + y - z = origin s x - z + y by abel]
    exact (size_add _ _).trans ((Nat.add_le_add hz hy).trans (by omega))
  exact (hn.path hl 0 (radius hs x)).length

def deviationCost (k : ℕ) :=
  (3 * ((2^k:ℕ):ℝ) + 1 + 3 * ((2^k:ℕ):ℝ) + 16^k) * (2 * ((3*2^k:ℕ):ℝ))

theorem deviationCost_pos (k : ℕ) : 0 < deviationCost k := by
  unfold deviationCost
  positivity

theorem displacement_bound {V B : Links} {s : ℕ} {L R : ℝ} (hs : 0 < s)
    (e : Edge) (hl : 0 ≤ L) (hr : 0 ≤ R)
    (hv : ∀ a : Edge, size (a.1-origin s e.1) ≤ 3*s → gap (V a) ≤ L)
    (hb : gap (B (cell s e.1,e.2)) ≤ R) :
    gap (displacement s V B e) ≤ 3*s*L + L + 3*s*L + R := by
  have hx : gap (frame s V e.1) ≤ 3*s*L :=
    frame_bound (x := e.1) hs (by rw [sub_self]; simp [size]) hl hv
  have hy := frame_bound (U := V) (x := step e.1 e.2) hs (next_origin hs e.1 e.2) hl hv
  have hc : gap (V e) ≤ L := hv e (by
    rw [residue]; exact (radius hs e.1).trans (by omega))
  have he : gap (reference s B e) ≤ R := by
    unfold reference
    split
    · exact hb
    rwa [gap_one]
  unfold displacement fixed Axial.gauge
  refine (gap_mul _ _).trans (add_le_add ?_ ((gap_inv _).trans_le he))
  exact (gap_mul _ _).trans (add_le_add ((gap_mul _ _).trans (add_le_add hx hc))
    ((gap_inv _).trans_le hy))

theorem deviation_tree (k : ℕ) (U : Links) (e : Edge) :
    gap (deviation k U e) = gap (deviation k
      (Axial.gauge (treeFrame (origin (2^k) e.1) U) U) e) := by
  rw [deviation_gauge,gap_conj]

theorem deviation_bound {U : Links} {δ : ℝ} (k : ℕ) (e : Edge)
    (hd : 0 ≤ δ) (h : FlatBox (origin (2^k) e.1) (3*2^k) δ U) :
    gap (deviation k U e) ≤ deviationCost k * δ := by
  rw [deviation_tree]
  let s := (2:ℕ)^k
  let V := Axial.gauge (treeFrame (origin s e.1) U) U
  let L := 2 * ((3*s:ℕ):ℝ) * δ
  have hs : 0 < s := by unfold s; positivity
  have hl : 0 ≤ L := by unfold L; positivity
  have hv (a : Edge) (ha : size (a.1-origin s e.1) ≤ 3*s) : gap (V a) ≤ L :=
    h.gauged hd a ha
  have hb : gap (Binary.raw^[k] V (cell s e.1,e.2)) ≤ 16^k*L :=
    Binary.localized_raw (U := U) k (cell s e.1) e.2 h hd
  refine (displacement_bound (B := Binary.raw^[k] V) hs e hl (by positivity) hv hb).trans_eq ?_
  unfold deviationCost L s
  ring

end KS.Cube
