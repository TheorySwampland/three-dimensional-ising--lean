module

public import NonGaussianQFT.Energy.Correction
public import NonGaussianQFT.Energy.Tent
import NonGaussianQFT.Energy.Rigidity
import NonGaussianQFT.Fourier.Energy
import NonGaussianQFT.Sliding.Actual
import NonzeroQFT.BalancedContactWitness

/-! At a scale of slow susceptibility growth, a tent cannot always be
corrected cheaply to vanish on the sites attached to a reflection plane.
The separation of two interacting tents determines the direction of the plane. -/

@[expose] public section
noncomputable section
namespace ConstructiveQFT.Model.Ising3D.ScalingLimit.Lattice

open Filter

/-- For every center at depth at least `3s/2`, a potential supported on the
surviving sites approximates the tent with mean error at most `δ` in units
of the tent energy scale. The large-box threshold may depend on the center. -/
def CanCorrect (ν : CriticalState) (s : ℕ) (δ : ℝ) : Prop :=
  ∀ (i : Fin 3) (a : Site), 3 * (s : ℤ) ≤ 2 * a i →
    ∃ u : ℕ → Finset Site → Profile,
      (∀ᶠ n in atTop, ∀ A, (u n A).support ⊆ (box n).filter (fun x => 0 < x i) \ A) ∧
      ∀ᶠ n in atTop, Grid.attached n i (fun A => energy ν (shift a (tent s) - u n A)) ≤
        δ * ((s : ℝ)^3 / boxSusceptibility ν s)

theorem deep_tent_support {s : ℕ} {i : Fin 3} {a : Site}
    (ha : 3 * (s : ℤ) ≤ 2 * a i) (x : Site) (hx : x ∈ (shift a (tent s)).support) :
    0 < x i := by
  rw [Finsupp.mem_support_iff, shift_apply] at hx
  have hd := natAbs_lt_of_tent_ne_zero hx i
  rw [Pi.sub_apply] at hd
  omega

/-- Reflect the lower center into the open positive half-space. Reflected
Cauchy–Schwarz then reduces the off-diagonal pairing to two diagonal ones. -/
private theorem opposite_tents_le {ν : CriticalState} (h : HasEnergyBound ν) {s : ℕ} {B : ℝ}
    (i : Fin 3) (hd : ∀ a : Site, 3 * (s : ℤ) ≤ 2 * a i →
      |cross ν (shift a (tent s)) (mirror i (shift a (tent s)))| ≤ B)
    (a : Site) (ha : 3 * (s : ℤ) ≤ 2 * a i) :
    |cross ν (shift a (tent s)) (shift (-a) (tent s))| ≤ B := by
  let b := reflectSite i (-a)
  have hb : 3 * (s : ℤ) ≤ 2 * b i := by simpa [b, reflectSite_apply] using ha
  have hm : mirror i (shift b (tent s)) = shift (-a) (tent s) := by
    rw [mirror_shift, mirror_tent, show reflectSite i b = -a from reflectSite_invol _ _]
  have hB := (abs_nonneg _).trans (hd a ha)
  rw [← hm, ← sq_le_sq₀ (abs_nonneg _) hB, sq_abs, sq B]
  refine (h.cross_mirror_sq_le i _ _ (deep_tent_support ha) (deep_tent_support hb)).trans ?_
  refine (le_abs_self _).trans ?_
  rw [abs_mul]
  exact mul_le_mul (hd a ha) (hd b hb) (abs_nonneg _) hB

/-- At even radius the midpoint is a lattice site. After translation the
centers are opposite, and at least one coordinate has depth at least `3s/2`. -/
private theorem distant_tents_le {ν : CriticalState} (h : HasEnergyBound ν) {s : ℕ} {B : ℝ}
    (he : Even s) (hd : ∀ (i : Fin 3) (a : Site), 3 * (s : ℤ) ≤ 2 * a i →
      |cross ν (shift a (tent s)) (mirror i (shift a (tent s)))| ≤ B)
    (z : Site) (hz : z ∉ box 2) :
    |cross ν (tent s) (shift (s • z) (tent s))| ≤ B := by
  obtain ⟨i, hi⟩ : ∃ i, z i ≤ -3 ∨ 3 ≤ z i := by
    by_contra! hclose
    apply hz
    refine Fintype.mem_piFinset.mpr fun i => Finset.mem_Icc.mpr ?_
    have := hclose i
    norm_num
    omega
  obtain ⟨k, hk⟩ := he
  let a : Site := k • z
  have hsum : s • z = a + a := by rw [hk, add_smul]
  have hai : a i = (k : ℤ) * z i := by simp [a, nsmul_eq_mul]
  rw [← cross_shift ν (-a), ← shift_add, hsum, neg_add_cancel_left]
  rcases hi with hi | hi
  · have ha : 3 * (s : ℤ) ≤ 2 * (-a) i := by
      rw [Pi.neg_apply, hai, hk, Nat.cast_add]
      linarith only [mul_le_mul_of_nonneg_left hi (Int.natCast_nonneg k)]
    simpa only [neg_neg] using opposite_tents_le h i (hd i) (-a) ha
  · rw [h.cross_symm]
    apply opposite_tents_le h i (hd i) a
    rw [hai, hk, Nat.cast_add]
    linarith only [mul_le_mul_of_nonneg_left hi (Int.natCast_nonneg k)]

/-- Slow growth implies an obstruction uniform over even base radii.
Otherwise the two reflected self-pairings would be too small to allow the
distant interaction forced by the tent refinements. -/
theorem exists_tent_obstruction (ν : CriticalState) :
    ∃ m : ℕ, 1 ≤ m ∧ ∃ δ : ℝ, 0 < δ ∧ ∀ s : ℕ, 0 < s → Even s →
      boxSusceptibility ν (s*m^4) ≤ 4 * (m : ℝ)^7 * boxSusceptibility ν s →
      ¬CanCorrect ν s δ := by
  have h := ν.hasEnergyBound
  obtain ⟨m, hm, _, _, ε, hε, hfar⟩ := h.exists_far_tent ν.selectionMMS ν.selectionSlidingInfrared
  obtain ⟨C, hC, htent⟩ := h.exists_tent_energy_upper
  let τ := min 1 (ε / (40 * C))
  have hτ : 0 < τ := lt_min one_pos (by positivity)
  have hsmall : τ * (40 * C) ≤ ε :=
    (le_div_iff₀ (by positivity : 0 < 40 * C)).mp (min_le_right _ _)
  let δ := ε * τ / 40
  have hδ : 0 < δ := by dsimp [δ]; positivity
  refine ⟨m, hm, δ, hδ, ?_⟩
  intro s hs he hrec hc
  let V := (s : ℝ)^3 / boxSusceptibility ν s
  have hV : 0 < V := div_pos (by positivity) (ν.boxSusceptibility_pos s)
  obtain ⟨z, _, hz, hlarge⟩ := hfar s hs hrec
  suffices hsmall' : |cross ν (tent s) (shift (s • z) (tent s))| ≤ ε / 2 * V from
    (not_lt_of_ge (hlarge.trans hsmall')) (mul_lt_mul_of_pos_right (half_lt_self hε) hV)
  apply distant_tents_le h he _ z hz
  intro i a ha
  obtain ⟨u, hu, herr⟩ := hc i a ha
  refine (h.cross_le_of_correction i _ (deep_tent_support ha) u hu
    (mul_nonneg hδ.le hV.le) hτ (min_le_left _ _) herr).trans ?_
  rw [energy_shift]
  calc
    _ ≤ 10 * τ * (C * V) + 10 * (δ * V) / τ :=
      add_le_add_left (mul_le_mul_of_nonneg_left (htent s hs) (by positivity)) _
    _ = (τ * (40 * C) + ε) / 4 * V := by dsimp only [δ]; field_simp; ring
    _ ≤ ε / 2 * V := mul_le_mul_of_nonneg_right (by linarith only [hsmall]) hV.le

end ConstructiveQFT.Model.Ising3D.ScalingLimit.Lattice
end
