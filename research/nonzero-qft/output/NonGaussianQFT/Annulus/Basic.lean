module

public import NonGaussianQFT.Annulus.Mark
public import NonGaussianQFT.Scale.Ratio
public import NonzeroQFT.BalancedContactWitness
public import NonGaussianQFT.Fourier.Energy
public import NonGaussianQFT.Mirror.MMS

/-! A geometrically decreasing sequence of lattice shells. A translated
tent lies in each shell. Its mass is divided by the susceptibility at
the shell radius. -/

@[expose] public section
noncomputable section
namespace ConstructiveQFT.Model.Ising3D.ScalingLimit.Annulus

open Grid ConstructiveQFT.Model.Ising3D.ScalingLimit.Lattice

/-- The scale ratio is a sixteenth power so all intermediate geometric
means used in energy estimates are integer lattice scales. -/
def rad (d t N j : ℕ) : ℕ := t * d ^ (16 * (N - j))

def center (x : Site) (r : ℕ) : Site := x + Pi.single 0 (2 * (r : ℤ))

def weight (ν : CriticalState) (x : Site) (r : ℕ) (w : Site) : ℝ :=
  tent r (w - center x r) / boxSusceptibility ν r

def sites (x : Site) (r : ℕ) := translate (center x r) (box r)

def count (ν : CriticalState) (x : Site) (r : ℕ) (K : Finset Site) : ℝ :=
  ∑ w ∈ K, weight ν x r w

/-- A clipped count, designed for a first-moment bound on the energy correction. -/
def score (ν : CriticalState) (x : Site) (r : ℕ) (K : Finset Site) : ℝ :=
  min 1 (count ν x r K)

def prefixScore (ν : CriticalState) (d t N k : ℕ) (x : Site) (K : Finset Site) : ℝ :=
  ∑ j ∈ Finset.range k, score ν x (rad d t N (j+1)) K

/-- An exponentially small probability of a prefix with too little
attached mass. The ambient box radius is sent to infinity last for
each fixed observation. -/
def HasPrefixTail (ν : CriticalState) (d : ℕ) (α C ρ : ℝ) : Prop :=
  ∀ t N k : ℕ, 0 < t → k ≤ N → ∀ (i : Fin 3) (x : Site),
    (rad d t N 0 : ℤ) ≤ 4 * x i →
    ∀ᶠ n in Filter.atTop, attached n i (fun K =>
      if x ∈ K ∧ prefixScore ν d t N k x K < α * (k : ℝ) then 1 else 0) ≤
        C * (boxSusceptibility ν (rad d t N 0) / (rad d t N 0 : ℝ)^3) * ρ^k

theorem rad_pos {d t : ℕ} (hd : 0 < d) (ht : 0 < t) (N j : ℕ) :
    0 < rad d t N j := by unfold rad; positivity

@[simp] theorem rad_last (d t N : ℕ) : rad d t N N = t := by simp [rad]

theorem rad_mul {N i j : ℕ} (d t : ℕ) (hi : i ≤ j) (hj : j ≤ N) :
    rad d t N j * d ^ (16 * (j - i)) = rad d t N i := by
  unfold rad
  rw [mul_assoc, ← pow_add, ← Nat.mul_add, show N-j+(j-i)=N-i by omega]

theorem rad_antitone {d : ℕ} (hd : 0 < d) (t N : ℕ) : Antitone (rad d t N) := by
  intro i j h
  unfold rad
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hd (by omega))

theorem weight_nonneg (ν : CriticalState) (x : Site) (r : ℕ) (w : Site) :
    0 ≤ weight ν x r w :=
  div_nonneg (tent_nonneg _ _) (ν.boxSusceptibility_pos r).le

theorem weight_zero_of_notMem {ν : CriticalState} {x w : Site} {r : ℕ} (h : w ∉ sites x r) :
    weight ν x r w = 0 := by
  have h' : (w - center x r) ∉ (tent r).support :=
    fun he => h (mem_translate.mpr (support_tent_subset r he))
  rw [weight, Finsupp.notMem_support_iff.mp h', zero_div]

theorem count_nonneg (ν : CriticalState) (x : Site) (r : ℕ) (K : Finset Site) :
    0 ≤ count ν x r K := Finset.sum_nonneg fun _ _ => weight_nonneg _ _ _ _

theorem score_nonneg (ν : CriticalState) (x : Site) (r : ℕ) (K : Finset Site) :
    0 ≤ score ν x r K := le_min zero_le_one (count_nonneg _ _ _ _)

theorem score_le_one (ν : CriticalState) (x : Site) (r : ℕ) (K : Finset Site) :
    score ν x r K ≤ 1 := min_le_left _ _

theorem prefixScore_nonneg (ν : CriticalState) (d t N k : ℕ) (x : Site) (K : Finset Site) :
    0 ≤ prefixScore ν d t N k x K := Finset.sum_nonneg fun _ _ => score_nonneg _ _ _ _

@[simp] theorem prefixScore_zero (ν : CriticalState) (d t N : ℕ) (x : Site) (K : Finset Site) :
    prefixScore ν d t N 0 x K = 0 := by simp [prefixScore]

theorem prefixScore_succ (ν : CriticalState) (d t N k : ℕ) (x : Site) (K : Finset Site) :
    prefixScore ν d t N (k+1) x K =
      prefixScore ν d t N k x K + score ν x (rad d t N (k+1)) K := Finset.sum_range_succ _ _

end ConstructiveQFT.Model.Ising3D.ScalingLimit.Annulus
end
