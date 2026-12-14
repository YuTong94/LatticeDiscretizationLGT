import KSRefinement.FreeCoordinates
import KSRefinement.CanonicalSchedule

/-!
# The periodic regular set in tree coordinates

The choice of radius, curvature threshold and lower bound on the fine
side precedes both periods. The equation is for the actual raw endpoint
used in the stopped pushforward.
-/
noncomputable section
namespace KS.Cube
open Axial Grid Trial

variable {N T s k n j : ℕ} {r η d : ℝ}

theorem side_dvd (N n j : ℕ) : 2^(n-j) ∣ N*2^n :=
  dvd_mul_of_dvd_right (pow_dvd_pow 2 (Nat.sub_le _ _)) _

theorem side_factor (N : ℕ) (hj : j ≤ n) : N * 2^j * 2^(n-j) = N * 2^n := by
  rw [mul_assoc,← pow_add,Nat.add_sub_of_le hj]

theorem belongs {U : SpaceTime N T} (hη : 0 < η) (hd : 2*d ≤ η^2)
    (hu : U ∈ support N T d) : Axial.Regular η (lift U) := by
  intro x i j
  apply le_of_sq_le_sq _ hη.le
  rw [gap_sq]
  exact (mul_le_mul_of_nonneg_left (hu x i j).le zero_le_two).trans hd

variable [NeZero N] [NeZero T]

theorem support_fixed (hs : 0 < s) (hn : s ∣ N) (ht : s ∣ T) (U : SpaceTime N T) :
    gridFix s U ∈ support N T d ↔ U ∈ support N T d := by
  change lift (gridFix s U) ∈ Tile.good d ↔ lift U ∈ Tile.good d
  rw [grid_lift hs hn ht]
  exact Tile.good_gauge _ _ _

theorem endpoint_fixed (j : ℕ) (U : States N T n) :
    Binary.endpoint N T n j (gridFix (2^(n-j)) U) = Binary.endpoint N T n j U := by
  rw [Binary.endpoint,Binary.endpoint,grid_lift (by positivity) (side_dvd _ _ _) (side_dvd _ _ _),
    fixed_raw]

theorem Domain.grid (h : Domain (n-j) r η) (hr : 0 < r) (hη : 0 < η)
    (hj : j ≤ n) (hd : 2*d ≤ η^2) {U : States N T n} (hu : U ∈ support _ _ d) :
    let B := lift (Binary.endpoint N T n j U)
    Axial.Regular (640^(n-j)*η) B ∧
      ∃! X : FreeCoords (N*2^n) (T*2^n) (2^(n-j)), (∀ e, ‖X e‖ < r) ∧
        realize (2^(n-j)) B (inflate X) = lift (gridFix (2^(n-j)) U) ∧
        constraint (n-j) B (inflate X) = 0 := by
  have hs : 0 < 2^(n-j) := by positivity
  have ht := belongs hη hd hu
  have hf := repeats U
  have hb := repeats (Binary.endpoint N T n j U)
  rw [Binary.lift_endpoint hj] at hb
  let Z := coords (2^(n-j)) (lift U) (Binary.raw^[n-j] (lift U))
  have hp : PeriodicCoords (N*2^n) (T*2^n) Z := by
    rw [← side_factor N hj,← side_factor T hj]
    apply coords_period hs _ hb
    rw [side_factor N hj,side_factor T hj]
    exact hf
  have hz : TreeZero (2^(n-j)) Z := fun _ he => coords_tree hs _ _ he.1 he.2
  obtain ⟨hi,he,hc⟩ := h.recover _ ht
  change Interior r Z at hi
  dsimp only
  rw [Binary.lift_endpoint hj,grid_lift hs (side_dvd _ _ _) (side_dvd _ _ _)]
  refine ⟨Binary.grouped_regular ht hη.le _,squeeze _ _ _ Z,?_,?_⟩
  · dsimp only
    rw [inflate_squeeze hp hz]
    exact ⟨squeeze_interior hi,he,hc⟩
  intro Y hy
  have hy' : inflate Y = Z := h.unique _ _ _ (inflate_interior hr _ hy.1) hy.2.1
  rw [← hy',squeeze_inflate]

theorem periodic_domain (k : ℕ) (c : ℝ) :
    ∃ r η M : ℝ, 0 < r ∧ 0 < η ∧ Domain k r η ∧
      ∀ N T : ℕ, ∀ [NeZero N] [NeZero T], ∀ n j, j ≤ n → n-j = k →
      M ≤ ((N*2^n:ℕ):ℝ) → ∀ d, d ≤ Tile.width N n c →
      ∀ U : States N T n, U ∈ support _ _ d →
        let B := lift (Binary.endpoint N T n j U)
        Axial.Regular (640^k*η) B ∧
          ∃! X : FreeCoords (N*2^n) (T*2^n) (2^k), (∀ e, ‖X e‖ < r) ∧
            realize (2^k) B (inflate X) = lift (gridFix (2^k) U) ∧
            constraint k B (inflate X) = 0 := by
  obtain ⟨r,η,hr,hη,h⟩ := domain k
  obtain ⟨M,hM⟩ := Filter.eventually_atTop.mp ((Tile.cutoff_small c).eventually
    (gt_mem_nhds (by positivity : 0 < η^2/2)))
  refine ⟨r,η,M,hr,hη,h,?_⟩
  intro N T _ _ n j hj he hm d hd U hu
  subst k
  have hle := hd.trans (hM _ hm).le
  exact h.grid hr hη hj (by linarith only [hle]) hu

end KS.Cube
