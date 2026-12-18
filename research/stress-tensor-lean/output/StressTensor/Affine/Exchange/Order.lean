module

public import StressTensor.Affine.Exchange.Pair
public import StressTensor.Affine.Exchange.Mesh

/-! Exact weighted comparison on one spin configuration and one outside
reading. This accounts for both orders of the detector strengths. -/

@[expose] public section
noncomputable section
namespace StressTensor.Affine.Exchange

open QFTModel.Ising3D
open UniqueCFT.Mixing (SpinLocal)
open UniqueCFT.Sharp (amplitude)
open scoped BigOperators

variable (ν : CriticalState) (D : Finset Site) (s t : ℕ) (V : Site → Speed) (G : Reading)

def experiment (a : ℝ) (o : Site) :=
  ∑ i : Label D s o, pairing ν
    (cell ν D (fun _ => a) (V (center D s o i)) 0 (label D s o) i) G

def expected (a : ℝ) := 𝔼 o : Offset s, experiment ν D s V G a o.val

def comparison (m : Mode) (x y : Site) :=
  pairing ν (mixed ν m D s t x y (V x - V y)) G

def residual (y : Site) :=
  pairing ν (column ν D (level (label D t y) (low ν s t) (high ν s t))
    (origin D t y) (V y)) G

def correction := ((t:ℝ)^3)⁻¹ * ∑ y ∈ footprint D t, residual ν D s t V G y

variable {D s t G} {T : Finset Site}

theorem grid_order (hs : 0 < s) (ht : 0 < t)
    (ho : ∀ o : Offset s, o.val ∈ D) (hu : ∀ u : Offset t, u.val ∈ D) (hg : SpinLocal T G) :
    expected ν D s V G (amplitude ν s) - expected ν D t V G (amplitude ν s) =
      average .grid D s t (comparison ν D s t V G .grid) := by
  let := offset_nonempty hs
  let := offset_nonempty ht
  let L (o : Offset s) := experiment ν D s V G (amplitude ν s) o.val
  let H (u : Offset t) := experiment ν D t V G (amplitude ν s) u.val
  have he : expected ν D s V G (amplitude ν s) - expected ν D t V G (amplitude ν s) =
      𝔼 u : Offset t, 𝔼 o : Offset s, (L o - H u) := by
    simp only [Finset.expect_sub_distrib, Fintype.expect_const]
    rfl
  rw [he, ← grid_average D hs ht]
  refine Finset.expect_congr rfl fun u _ => ?_
  rw [← Finset.expect_sum_comm]
  refine Finset.expect_congr rfl fun o _ => ?_
  unfold L H experiment
  refine (grid_pair ν D (label D s o.val) (label D t u.val)
    (fun i => V (center D s o.val i)) (fun j => V (center D t u.val j))
    (strength ν s) hg).trans ?_
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  exact congrArg (fun F => pairing ν F G)
    (anchor_mixed ν .grid (s := s) hs ht (ho o) (hu u) i j _)

theorem upgrade_order (s : ℕ) (ht : 0 < t) (hu : ∀ u : Offset t, u.val ∈ D)
    (hg : SpinLocal T G) :
    expected ν D t V G (high ν s t) - expected ν D t V G (low ν s t) =
      average .upgrade D s t (comparison ν D s t V G .upgrade) + correction ν D s t V G := by
  unfold expected correction
  rw [← upgrade_average s ht hu, ← footprint_average D ht,
    ← Finset.expect_sub_distrib, ← Finset.expect_add_distrib]
  refine Finset.expect_congr rfl fun u _ => ?_
  let p := label D t u.val
  let L := level p (low ν s t) (high ν s t)
  let X i := V (center D t u.val i)
  let : Nonempty (Label D t u.val) := ⟨origin D t u.val⟩
  have he := precision_pair ν D p X X L hg
  have hempty : L ∅ = fun _ => low ν s t := level_empty _ _ _
  have hfull : L Finset.univ = fun _ => high ν s t := level_full _ _ _
  rw [hempty, hfull] at he
  refine he.trans (congrArg₂ (· + ·) ?_ ?_)
  · refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
    exact congrArg (fun F => pairing ν F G)
      (anchor_mixed ν .upgrade (s := s) ht ht (hu u) (hu u) i j (X i - X j))
  refine Finset.sum_congr rfl fun j _ => ?_
  exact congrArg (fun F => pairing ν F G)
    (anchor_column ν ht (hu u) (low ν s t) (high ν s t) j (X j))

theorem order_le (hs : 0 < s) (ht : 0 < t)
    (ho : ∀ o : Offset s, o.val ∈ D) (hu : ∀ u : Offset t, u.val ∈ D) (hg : SpinLocal T G) :
    |expected ν D t V G (amplitude ν t) - expected ν D s V G (amplitude ν s)| ≤
      |average .grid D s t (comparison ν D s t V G .grid)| +
      |average .upgrade D s t (comparison ν D s t V G .upgrade)| + |correction ν D s t V G| := by
  have he := upgrade_order ν V s ht hu hg
  have he' : |expected ν D t V G (amplitude ν t) - expected ν D t V G (amplitude ν s)| =
      |average .upgrade D s t (comparison ν D s t V G .upgrade) + correction ν D s t V G| := by
    rw [← he, high, low]
    rcases le_total (amplitude ν s) (amplitude ν t) with h | h
    · rw [max_eq_right h, min_eq_left h]
    rw [max_eq_left h, min_eq_right h, abs_sub_comm]
  apply (abs_sub_le _ (expected ν D t V G (amplitude ν s)) _).trans
  rw [he', abs_sub_comm (expected ν D t V G (amplitude ν s)),
    grid_order ν V hs ht ho hu hg, add_comm, add_assoc]
  exact add_le_add_right (abs_add_le _ _) _

end StressTensor.Affine.Exchange
end
