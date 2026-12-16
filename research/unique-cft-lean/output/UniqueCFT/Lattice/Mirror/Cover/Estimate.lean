module

public import UniqueCFT.Lattice.Mirror.Cover.Boundary
public import UniqueCFT.Lattice.Mirror.Cover.Union
public import UniqueCFT.Lattice.Mirror.Region

/-! Separation and two-point comparison for patches on concentric
boundaries. An arbitrarily small exhaustion error for each fixed pair
is absorbed into its strictly positive majorant. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Mirror.Cover

open ConstructiveQFT.Model.Ising3D.ScalingLimit Grid
open IsingI.BoxHit IsingI.Harnack Wiring Filter

/-- A margin of four accommodates the buffers of both boundaries. -/
def Admissible (M r : ℕ) (i : Fin 3) (p : Site × ℕ) : Prop :=
  0 < p.1 i ∧ latticeRadius p.1 = r ∧ 4 * (M + 1) * p.2 ≤ (p.1 i).toNat

def weight (ν : CriticalState) (i : Fin 3) (p : Site × ℕ) : ℝ :=
  (p.1 i : ℝ) / patchScale ν p.2

/-- The infinite-volume mirror difference estimate used at the outer scale. -/
def DifferenceEstimate (ν : CriticalState) (D : ℝ) : Prop :=
  ∀ R : ℕ, 0 < R → ∀ (i : Fin 3) (x y : Site), 0 < x i → 0 < y i →
    R ≤ 2 * latticeRadius (y - x) →
    spinCorrelation ν (y - x) - spinCorrelation ν (reflectSite i y - x) ≤
      D * density ν R * (x i : ℝ) * (y i : ℝ) / (R : ℝ) ^ 2

variable {ν : CriticalState} {M r R : ℕ} {i : Fin 3} {p q : Site × ℕ} {C D : ℝ}

theorem Admissible.buffer (hp : Admissible M r i p) :
    M * p.2 ≤ (p.1 i).toNat ∧ 4 * (M * p.2) ≤ r := by
  have hl := hp.2.2
  rw [mul_assoc, add_mul, one_mul] at hl
  have ht := (coord_bound p.1 i).trans hp.2.1.le
  omega

theorem Admissible.separated (hr : 0 < r) (hR : 2 * r ≤ R)
    (hp : Admissible M r i p) (hq : Admissible M R i q) :
    M * p.2 + M * q.2 ≤ latticeRadius (q.1 - p.1) ∧
    0 < latticeRadius (q.1 - p.1) ∧ R ≤ 2 * latticeRadius (q.1 - p.1) := by
  have hd := radius_triangle q.1 p.1 0
  rw [sub_zero, sub_zero, hp.2.1, hq.2.1] at hd
  have hs := hp.buffer.2
  have ht := hq.buffer.2
  omega

theorem Admissible.weight_pos (hp : Admissible M r i p) (ν : CriticalState) :
    0 < weight ν i p := div_pos (Int.cast_pos.mpr hp.1) (patchScale_pos _ _)

theorem eventually_pair (hC : 0 < C) (hb : PatchBound ν M C)
    (hD : 0 < D) (hd : DifferenceEstimate ν D) (hr : 0 < r) (hR : 2 * r ≤ R)
    (hp : Admissible M r i p) (hq : Admissible M R i q) :
    ∀ᶠ N : ℕ in atTop, disagree (foldedBox N i) (patch N p.1 p.2) (patch N q.1 q.2) ≤
      2 * C * D * density ν R / (R : ℝ) ^ 2 * (weight ν i p * weight ν i q) := by
  obtain ⟨hbuf, hpos, hsep⟩ := hp.separated hr hR hq
  have hR' : 0 < R := by omega
  have hdiff := hd R hR' i _ _ hp.1 hq.1 hsep
  let K := C / (patchScale ν p.2 * patchScale ν q.2)
  let L := D * density ν R * (p.1 i : ℝ) * (q.1 i : ℝ) / (R : ℝ) ^ 2
  have hK : 0 < K := div_pos hC (mul_pos (patchScale_pos _ _) (patchScale_pos _ _))
  have hL : 0 < L := div_pos (mul_pos (mul_pos (mul_pos hD (density_pos _ hR'))
    (Int.cast_pos.mpr hp.1)) (Int.cast_pos.mpr hq.1)) (by positivity)
  filter_upwards [hb i _ _ _ _ hp.1 hq.1 hp.buffer.1 hq.buffer.1 hbuf hpos
    (K * L) (mul_pos hK hL)] with N hN
  refine hN.trans ((add_le_add_left (mul_le_mul_of_nonneg_left hdiff hK.le) _).trans_eq ?_)
  simp only [K, L, weight, div_eq_mul_inv, mul_inv_rev]
  ring

end UniqueCFT.Mirror.Cover
end
