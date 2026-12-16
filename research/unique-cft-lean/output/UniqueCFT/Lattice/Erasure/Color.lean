module

public import UniqueCFT.Lattice.Erasure.Kernel
public import UniqueCFT.Lattice.Cluster.MonotonePair

/-!
# Reading the color of the terminal cluster

On a fixed bond configuration, a site in the terminal cluster has the
terminal color. The remaining clusters average to zero against that color.
This identifies the first cluster moment exactly. The same identity gives
all the fourth-moment bounds by a finite Jensen inequality.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Erasure

open scoped Classical
open ConstructiveQFT.Model.Ising3D.ScalingLimit
open RandomCurrent Graph
open UniqueCFT.Mixing UniqueCFT.Mirror

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
variable (g : Graph V E)

theorem color_pair (D : Finset V) (x i : V) (B : Finset E) :
    fkBond g D B * spinAvg (fun σ => if fkAligned g B σ then
        DSS.sgn (σ x) * DSS.sgn (σ i) else 0) =
      fkMass g D B * reaches g x {i} B := by
  have h := fkWiredMass_pair g D (Finset.mem_singleton_self x) (Finset.mem_singleton_self i) B
  have h₀ : fkWired {x} {i} = fun _ => True := by
    funext σ
    simp [fkWired]
  rw [h₀, fkWiredMass_free] at h
  simpa only [reaches, ↓reduceIte, mul_ite, mul_one, mul_zero] using h.symm

omit [DecidableEq E] in
theorem reaches_zero_off {D : Finset V} {x i : V} (hx : x ∈ D) (hi : i ∉ D)
    {B : Finset E} (hb : B ⊆ g.edges D) : reaches g x {i} B = 0 := by
  rw [reaches_singleton, ite_eq_right]
  exact fun h => hi (g.cluster_subset hb hx (g.mem_cluster.mpr h))

/-- Zero extension of the spin carried by one sector. -/
def onSector (D : Finset V) (i : V) (σ : V → Bool) : ℝ :=
  if i ∈ D then DSS.sgn (σ i) else 0

theorem color_pair_sector {D : Finset V} {x : V} (hx : x ∈ D) (i : V)
    {B : Finset E} (hb : B ⊆ g.edges D) :
    fkBond g D B * spinAvg (fun σ => if fkAligned g B σ then
      DSS.sgn (σ x) * onSector D i σ else 0) =
      fkMass g D B * reaches g x {i} B := by
  by_cases hi : i ∈ D
  · simpa only [onSector, hi, ↓reduceIte] using color_pair g D x i B
  · simp [onSector, hi, reaches_zero_off g hx hi hb, spinAvg]

theorem spinAvg_reaches {D : Finset V} {x : V} (hx : x ∈ D) (i : V) :
    spinAvg (fun σ => Mirror.weight g D σ * bondTest g D (reaches g x {i}) σ) =
      spinAvg (fun σ => Mirror.weight g D σ * (DSS.sgn (σ x) * onSector D i σ)) := by
  rw [bondTest_mass, weight_eq, fkExpansion]
  exact Finset.sum_congr rfl fun B hb =>
    (color_pair_sector g hx i (Finset.mem_powerset.mp hb)).symm

/-- Tangent bound for the fourth power, valid also for negative arguments. -/
theorem fourth_tangent (a b : ℝ) : 4 * a^3 * b ≤ b^4 + 3 * a^4 := by
  have h := mul_nonneg (sq_nonneg (b - a)) (add_nonneg (sq_nonneg (b + a))
    (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (sq_nonneg a)))
  linarith only [h]

theorem fourth_mean_le {ι : Type*} {S : Finset ι} (p f : ι → ℝ)
    (hp : ∀ i ∈ S, 0 ≤ p i) (hs : ∑ i ∈ S, p i = 1) :
    (∑ i ∈ S, p i * f i) ^ 4 ≤ ∑ i ∈ S, p i * (f i)^4 := by
  let a := ∑ i ∈ S, p i * f i
  have h : 4 * a^3 * a ≤ (∑ i ∈ S, p i * (f i)^4) + 3 * a^4 := by
    calc
      _ = ∑ i ∈ S, p i * (4 * a^3 * f i) := by
        conv_lhs => rhs; unfold a
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => mul_left_comm _ _ _
      _ ≤ ∑ i ∈ S, p i * ((f i)^4 + 3 * a^4) :=
        Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (fourth_tangent a _) (hp i hi)
      _ = _ := by simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hs, one_mul]
  change a ^ 4 ≤ _
  linarith only [h]

omit [Fintype V] in
theorem bondTest_fourth (D : Finset V) (F : Finset E → ℝ) (σ : V → Bool) :
    (bondTest g D F σ) ^ 4 ≤ bondTest g D (fun B => F B ^ 4) σ :=
  fourth_mean_le _ F (fun _ _ => bondKernel_nonneg g D σ _) (bondKernel_sum g D σ)

end UniqueCFT.Erasure

end
