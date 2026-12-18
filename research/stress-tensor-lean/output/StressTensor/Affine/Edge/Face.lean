module

public import StressTensor.Affine.Edge.Partition
public import UniqueCFT.Lattice.Report.Response.Block.Panel

/-! A rectangular low cell sees at most one internal face in each
direction if its diameter is smaller than the coarse spacing. Values
attached to the coarse labels can have arbitrary signs or omissions. -/

@[expose] public section
noncomputable section
namespace StressTensor.Affine.Edge

open QFTModel.Ising3D UniqueCFT.Report
open UniqueCFT.Report.Response.Block (owner owner_mem owner_eq)
open ConstructiveQFT.Model.Ising3D.ScalingLimit (latticeRadius)
open IsingI.Harnack (coord_bound)

variable {T D : Finset Site} {x y o : Site} {b : Site → ℝ} {d : Fin 3} {n : ℕ}

def Rectangle (T : Finset Site) : Prop :=
  ∃ a z : Site, ∀ x : Site, x ∈ T ↔ ∀ j, a j ≤ x j ∧ x j ≤ z j

def OnCoarseGrid (D : Finset Site) (n : ℕ) (o : Site) (b : Site → ℝ) : Prop :=
  ∀ i ∈ D, ∀ j ∈ D, owner n (i-o) = owner n (j-o) → b i = b j

theorem constant_grid (D : Finset Site) (n : ℕ) (o : Site) (c : ℝ) :
    OnCoarseGrid D n o (fun _ => c) := fun _ _ _ _ _ => rfl

/-- Lower endpoint of a coarse cell in one coordinate. -/
def start (n : ℕ) (k : ℤ) : ℤ := (n : ℤ) * k - (n : ℤ) / 2

theorem start_le (hn : 0 < n) (x : Site) (d : Fin 3) : start n (owner n x d) ≤ x d := by
  have he := Seam.mem_cell.mp (owner_mem hn x) d
  simp only [Pi.sub_apply, Pi.smul_apply, nsmul_eq_mul n (owner n x d)] at he
  unfold start
  omega

theorem lt_end (hn : 0 < n) (x : Site) (d : Fin 3) : x d < start n (owner n x d) + n := by
  have he := Seam.mem_cell.mp (owner_mem hn x) d
  simp only [Pi.sub_apply, Pi.smul_apply, nsmul_eq_mul n (owner n x d)] at he
  unfold start
  omega

theorem start_gap (n : ℕ) {i j : ℤ} (h : i < j) :
    start n i + n ≤ start n j := by
  have he := mul_le_mul_of_nonneg_left (show i + 1 ≤ j by omega) (Int.natCast_nonneg n)
  rw [mul_add, mul_one] at he
  unfold start
  omega

theorem owner_jump (hn : 0 < n) (hne : owner n (x - Pi.single d 1) ≠ owner n x) :
    x d = start n (owner n x d) := by
  have hle := start_le hn x d
  by_contra h
  apply hne
  apply owner_eq hn
  rw [Seam.mem_cell]
  intro i
  have hi := Seam.mem_cell.mp (owner_mem hn x) i
  by_cases he : i = d
  · subst i
    simp only [Pi.sub_apply, Pi.single_eq_same, Pi.smul_apply, nsmul_eq_mul n (owner n x d)] at hi ⊢
    unfold start at h hle
    omega
  simpa [he] using hi

/-- If the masked coefficients change across an internal edge, its
upper endpoint is on a coarse lower face. -/
theorem OnCoarseGrid.face (hc : OnCoarseGrid D n o b) (hn : 0 < n)
    (hu : T ⊆ D) (hx : x ∈ T) (hx' : x - Pi.single d 1 ∈ T)
    (hb : x ∈ boundary T b (Pi.single d 1)) :
    x d - o d = start n (owner n (x-o) d) := by
  refine owner_jump (x := x-o) hn ?_
  intro he
  rw [sub_right_comm] at he
  have hxv := hc _ (hu hx') _ (hu hx) he
  rw [mem_boundary, jump, masked, masked, ite_eq_left hx', ite_eq_left hx, hxv, sub_self] at hb
  exact hb rfl

/-- A cell has at most two external faces and one internal jump plane. -/
theorem sparse_grid (hn : 0 < n) (hc : OnCoarseGrid D n o b) (hsub : T ⊆ D)
    (ht : Rectangle T) (hd : ∀ i ∈ T, ∀ j ∈ T, latticeRadius (j-i) < n)
    (d : Fin 3) : Sparse d 3 (boundary T b (Pi.single d 1)) := by
  obtain ⟨a, z, hrect⟩ := ht
  have hcst : ∃ c : ℤ, ∀ x ∈ T, x - Pi.single d 1 ∈ T →
      x ∈ boundary T b (Pi.single d 1) → x d = c := by
    by_cases h : ∃ y ∈ T, y - Pi.single d 1 ∈ T ∧ y ∈ boundary T b (Pi.single d 1)
    · obtain ⟨y, hy, hy', hby⟩ := h
      refine ⟨y d, fun x hx hx' hbx => ?_⟩
      have h₁ := hc.face hn hsub hx hx' hbx
      have h₂ := hc.face hn hsub hy hy' hby
      have hclose := (coord_bound (x-y) d).trans_lt (hd y hy x hx)
      rw [Pi.sub_apply] at hclose
      rcases lt_trichotomy (owner n (x-o) d) (owner n (y-o) d) with hlt | he | hgt
      · have := start_gap n hlt
        omega
      · rw [he] at h₁
        omega
      have := start_gap n hgt
      omega
    exact ⟨0, fun x hx hx' hb => (h ⟨x,hx,hx',hb⟩).elim⟩
  obtain ⟨c,hcst⟩ := hcst
  refine ⟨{a d, z d+1, c}, ?_, fun x hx => ?_⟩
  · have h₁ := Finset.card_insert_le (a d) ({z d+1, c} : Finset ℤ)
    have h₂ := Finset.card_insert_le (z d+1) ({c} : Finset ℤ)
    rw [Finset.card_singleton] at h₂
    omega
  simp only [Finset.mem_insert, Finset.mem_singleton]
  by_cases hm : x ∈ T
  · by_cases hm' : x - Pi.single d 1 ∈ T
    · exact Or.inr (Or.inr (hcst x hm hm' hx))
    left
    have hd' := (hrect x).mp hm d
    by_contra hne
    apply hm'
    rw [hrect]
    intro j
    by_cases hj : j = d
    · subst j
      rw [Pi.sub_apply, Pi.single_eq_same]
      omega
    simpa [hj] using (hrect x).mp hm j
  have hm' : x - Pi.single d 1 ∈ T := by
    by_contra h
    exact (mem_boundary.mp hx) (by simp [jump, masked, hm, h])
  right; left
  have hd' := (hrect _).mp hm' d
  rw [Pi.sub_apply, Pi.single_eq_same] at hd'
  by_contra hne
  apply hm
  rw [hrect]
  intro j
  by_cases hj : j = d
  · subst j
    omega
  simpa [hj] using (hrect _).mp hm' j

end StressTensor.Affine.Edge
end
