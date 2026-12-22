import KSRefinement.TrackLocalSum

/-!
# Spatial estimates for the full transport hierarchy

Group the two links at a vertex, differentiate the resulting
extensive sum, and integrate the next local source. The constants
and positive rates may depend on the order, never on the period.
-/
noncomputable section
namespace KS.Microscopic.Path
open Wilson Energy Filter Topology Set Real Finset Metric Function Decay Smooth
open scoped Classical
set_option synthInstance.maxSize 2048

variable {N M : ℕ} [NeZero N] [NeZero M] {x z : Vertex N} {y w : Vertex M}
  {p : Data N} {q : Data M} {R r s t A B C D η θ β : ℝ} {n k : ℕ}
  {e l : Link N} {i : Fin 2} {j : Fin 3}
variable {a b : Plane}
variable {F G : SiteFn}

def siteTotal (n : ℕ) : SiteFn := fun N _ x p => ∑ i : Fin 2, siteLayer n i N x p

theorem siteTotal_regular (n : ℕ) : RegularSites (siteTotal n) :=
  fun N _ x => Good.sum fun i _ => layer_regular n i N x

theorem normalized_sum (N : ℕ) [NeZero N] (n : ℕ) :
    normalized (N := N) n = sumSites (siteTotal n) N := by
  funext p
  rw [normalized,total,Fintype.sum_prod_type]
  rfl

def siteGrad (n : ℕ) (i : Fin 2) (j : Fin 3) : SiteFn :=
  fun _ _ x => leftD ((x,i),j) (normalized n)

def siteSource (n : ℕ) (i : Fin 2) : SiteFn := fun _ _ x => source n normalized (x,i)

theorem grad_local (h : Local (siteTotal n)) (i : Fin 2) (j : Fin 3) : Local (siteGrad n i j) := by
  have he : siteGrad n i j = sumD i j (siteTotal n) := by
    funext N _ x
    exact congrArg (leftD ((x,i),j)) (normalized_sum N n)
  rw [he]
  exact h.sum_left (siteTotal_regular n) i j

theorem source_local (h : ∀ k ≤ n, Local (siteTotal k)) (i : Fin 2) :
    Local (siteSource n i) := by
  have ha : Local (fun N _ x p => layerLap (normalized n) (x,i) p) :=
    Local.sum (s := univ) (f := fun j => markD i j (siteGrad n i j))
      (fun j _ => (grad_local (h n le_rfl) i j).left i j)
  have hb (k : ℕ) (hk : k ∈ range (n+1)) :
      Local (fun N _ x p => layerPair (normalized k) (normalized (n-k)) (x,i) p) := by
    exact Local.sum (s := univ)
      (f := fun j N _ x p => siteGrad k i j N x p * siteGrad (n-k) i j N x p)
      (fun j _ => (grad_local (h k (Nat.le_of_lt_succ (mem_range.mp hk))) i j).mul
        (grad_local (h (n-k) (Nat.sub_le ..)) i j))
  exact (Local.const (1/2)).mul (ha.add (Local.sum (s := range (n+1))
    (f := fun k N _ x p => layerPair (normalized k) (normalized (n-k)) (x,i) p) hb))

theorem source_regular (n : ℕ) (i : Fin 2) : RegularSites (siteSource n i) :=
  fun _ _ x => source_good (n := n) (u := normalized) (fun k _ => normalized_good k) (x,i)

theorem layer_next_local (h : ∀ k ≤ n, Local (siteTotal k)) (i : Fin 2) :
    Local (siteLayer (n+1) i) := by
  have he : siteLayer (n+1) i = nextSites n (siteSource n i) := by
    funext N _ x
    exact layer_succ n (x,i)
  rw [he]
  exact (source_local h i).next (source_regular n i) n

theorem siteTotal_local (n : ℕ) : Local (siteTotal n) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    apply Local.sum (s := univ) (f := siteLayer n)
    intro i _
    cases n with
    | zero => exact first_local i
    | succ n => exact layer_next_local (fun k hk => ih k (Nat.lt_succ_of_le hk)) i

theorem layer_local (n : ℕ) (i : Fin 2) : Local (siteLayer n i) := by
  cases n with
  | zero => exact first_local _
  | succ n => exact layer_next_local (fun k _ => siteTotal_local k) _

theorem normalized_columns (n : ℕ) : ∃ C, 1 ≤ C ∧
    ∀ (N : ℕ) [NeZero N], Columns (normalized (N := N) n) C := by
  obtain ⟨C,hc,h⟩ := (siteTotal_local n).core_columns (siteTotal_regular n)
  exact ⟨C,hc,fun N _ => by rw [normalized_sum]; exact h N⟩

theorem normalized_finite (J : ℕ) : ∃ C, 1 ≤ C ∧
    ∀ (N : ℕ) [NeZero N], ∀ n ≤ J, Columns (normalized (N := N) n) C := by
  induction J with
  | zero =>
    obtain ⟨C,hc,h⟩ := normalized_columns 0
    exact ⟨C,hc,fun N _ n hn => by rw [Nat.eq_zero_of_le_zero hn]; exact h N⟩
  | succ J ih =>
    obtain ⟨A,ha,hh⟩ := ih
    obtain ⟨B,_,hb⟩ := normalized_columns (J+1)
    refine ⟨max A B,ha.trans (le_max_left ..),?_⟩
    intro N _ n hn p hp e
    rcases Nat.eq_or_lt_of_le hn with h|h
    · subst n; exact (hb N hp e).mono (le_max_right ..)
    exact (hh N n (Nat.le_of_lt_succ h) hp e).mono (le_max_left ..)

end KS.Microscopic.Path
