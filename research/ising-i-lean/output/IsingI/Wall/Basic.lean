module

public import IsingI.Wired.Basic
public import NonGaussianQFT.Deletion.DSSInfluence

/-! A bounded field on a single lattice plane. The condition at depth n
quantifies over all finite domains, so failure supplies a finite witness. -/

@[expose] public section
noncomputable section
namespace IsingI.Wall

open ConstructiveQFT.Model.Ising3D.ScalingLimit
open ConstructiveQFT.Model.Ising3D.ScalingLimit.DSS

/-- Count each lattice bond in its positive orientation. -/
def J (D : Finset Site) (x y : ↥D) : ℝ :=
  ∑ i : Fin 3, if y.val = x.val + Pi.single i 1 then criticalBeta else 0

theorem J_nonneg (D : Finset Site) (x y : ↥D) : 0 ≤ J D x y :=
  Finset.sum_nonneg fun _ _ => ite_nonneg criticalBeta_nonneg le_rfl

/-- The strength at one face is one crossing bond per vertex. -/
def wall (D : Finset Site) (x : ↥D) : ℝ :=
  if x.val 0 = 0 then criticalBeta else 0

theorem wall_nonneg (D : Finset Site) : 0 ≤ wall D :=
  fun _ => ite_nonneg criticalBeta_nonneg le_rfl

/-- Every finite wall response at a specified depth is below a level. -/
def AtLevel (n : ℕ) (A : ℝ) : Prop :=
  ∀ (D : Finset Site) (x : ↥D), x.val 0 = (n : ℤ) → mean (J D) (wall D) x ≤ A

theorem AtLevel.mono {n : ℕ} {A B : ℝ} (h : AtLevel n A) (hAB : A ≤ B) : AtLevel n B :=
  fun D x hx => (h D x hx).trans hAB

/-- Adding a nonnegative source increases magnetization by at most twice
the magnetization from that source alone, even in a signed background. -/
theorem mean_add_le {V : Type*} [Fintype V] {K : V → V → ℝ}
    (hK : ∀ i j, 0 ≤ K i j) (g : V → ℝ) {h : V → ℝ} (hh : 0 ≤ h) (x : V) :
    mean K (g + h) x ≤ mean K g x + 2 * mean K h x := by
  have hd := influence K hK g h hh x
  rw [mean_neg] at hd
  have hm := mean_mono K hK (g - h) g (sub_le_self _ hh) x
  linarith

/-- Summing the influence comparison gives a finite family bound. -/
theorem mean_sum_le {V ι : Type*} [Fintype V] {K : V → V → ℝ}
    (hK : ∀ i j, 0 ≤ K i j) (s : Finset ι) (f : ι → V → ℝ)
    (hf : ∀ i, 0 ≤ f i) (x : V) :
    mean K (∑ i ∈ s, f i) x ≤ 2 * ∑ i ∈ s, mean K (f i) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [mean_zero]
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, add_comm (f i)]
    exact (mean_add_le hK _ (hf i) x).trans (by linarith)

end IsingI.Wall
end
