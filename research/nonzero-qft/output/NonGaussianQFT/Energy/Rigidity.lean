module

public import NonGaussianQFT.Energy.RigidityTent
public import NonGaussianQFT.Energy.Tiling
public import NonGaussianQFT.Scale.Ratio
import NonzeroQFT.BalancedContactWitness

/-! Two refinements of the same discrete tent force a nonzero interaction
between distant cells whenever susceptibility has sufficiently slow growth.
All length ratios and the interaction threshold are uniform in the base radius. -/

@[expose] public section
noncomputable section
namespace ConstructiveQFT.Model.Ising3D.ScalingLimit.Lattice.HasEnergyBound

variable {ν : CriticalState}

/-- In units of the small tent, the inverse energy scale at the first
refinement grows faster than the linear error in the tiling estimate. -/
private theorem record_volume {m s : ℕ} (hm : 0 < m) (hs : 0 < s)
    (hrec : boxSusceptibility ν (s*m^4) ≤ 4 * (m : ℝ)^7 * boxSusceptibility ν s) :
    (m : ℝ)^5 * ((s : ℝ)^3 / boxSusceptibility ν s) ≤
      4 * (((s*m^4 : ℕ) : ℝ)^3 / boxSusceptibility ν (s*m^4)) := by
  have hχ := ν.boxSusceptibility_pos s
  have hχ' := ν.boxSusceptibility_pos (s*m^4)
  have hm' : 0 < (m : ℝ) := Nat.cast_pos.mpr hm
  have hs' : 0 < (s : ℝ) := Nat.cast_pos.mpr hs
  push_cast
  field_simp
  linarith

/-- Susceptibility per unit radius controls the change of energy scale
between the two refinements. -/
private theorem enlarged_volume {K : ℝ}
    (hχ : ∀ t R : ℕ, 0 < t → t ≤ R →
      boxSusceptibility ν t / (t : ℝ) ≤ K * (boxSusceptibility ν R / (R : ℝ)))
    {s t L : ℕ} (hs : 0 < s) (ht : 0 < t) (hL : 1 ≤ L) :
    ((s*(L*t) : ℕ) : ℝ)^3 / boxSusceptibility ν (s*(L*t)) ≤
      K * (L : ℝ)^2 * (((s*t : ℕ) : ℝ)^3 / boxSusceptibility ν (s*t)) := by
  have hχ' := hχ (s*t) (s*(L*t)) (Nat.mul_pos hs ht)
    (Nat.mul_le_mul_left s (Nat.le_mul_of_pos_left t hL))
  have hp := ν.boxSusceptibility_pos (s*t)
  have hp' := ν.boxSusceptibility_pos (s*(L*t))
  have hs' : 0 < (s : ℝ) := Nat.cast_pos.mpr hs
  have ht' : 0 < (t : ℝ) := Nat.cast_pos.mpr ht
  have hL' : 0 < (L : ℝ) := Nat.cast_pos.mpr hL
  push_cast at hχ' ⊢
  field_simp at hχ' ⊢
  linarith

/-- A single upper bound for both tiling errors, in the energy units of
the first refinement. -/
private theorem tiling_error {c C D L m u v e a : ℝ} (hc : 0 < c) (hC : 0 < C)
    (hD : 0 < D) (hL : 1 ≤ L) (hm : 1 ≤ m) (hu : 0 < u)
    (hrec : m^5 * u ≤ 4 * v) (hlarge : 8 * D * (C + 1) * L ≤ c * m)
    (he : e ≤ C * u) (ha : 0 < a) (hab : a ≤ L*m^4) :
    D * (a * e + a^6 * (1 / (L*m^4)^6 * u)) ≤ c/2 * v := by
  have hT : 1 ≤ L*m^4 := one_le_mul_of_one_le_of_one_le hL (one_le_pow₀ hm)
  calc
    _ ≤ D * ((L*m^4) * (C*u) + (L*m^4)^6 * (1 / (L*m^4)^6 * u)) := by
      apply mul_le_mul_of_nonneg_left _ hD.le
      refine add_le_add ?_ ?_
      · exact (mul_le_mul_of_nonneg_left he ha.le).trans
          (mul_le_mul_of_nonneg_right hab (by positivity))
      · gcongr
    _ = D * ((L*m^4) * (C*u) + u) := by field_simp
    _ ≤ D * ((L*m^4) * (C*u) + (L*m^4) * u) := by
      gcongr
      exact le_mul_of_one_le_left hu.le hT
    _ = (8 * D * (C+1) * L) * (m^4 * u / 8) := by ring
    _ ≤ (c*m) * (m^4 * u / 8) := mul_le_mul_of_nonneg_right hlarge (by positivity)
    _ = c/8 * (m^5 * u) := by ring
    _ ≤ c/8 * (4*v) := mul_le_mul_of_nonneg_left hrec (by positivity)
    _ = _ := by ring

/-- A common coefficient of the two squared tent norms would force
volume growth in the enlargement ratio. The energy only grows quadratically. -/
private theorem incompatible_tilings {c C K L t v τ e f a b : ℝ}
    (hc : 0 < c) (hL : 1 ≤ L) (hv : 0 < v)
    (hlarge : C * K + c/2 < L*c / (2*64*27))
    (ha : 0 < a) (ha' : a ≤ 27*t^3) (hb : (L*t)^3 / 64 ≤ b)
    (he : c*v ≤ e) (hf : f ≤ C * (K*L^2*v))
    (herr : |e - τ*a| ≤ c/2*v) (herr' : |f - τ*b| ≤ c/2*v) :
    False := by
  have hsmall : c/2*v ≤ τ*a := by linarith [(abs_le.mp herr).2]
  have hτ : 0 < τ := pos_of_mul_pos_left ((by positivity : 0 < c/2*v).trans_le hsmall) ha.le
  have h₁ : L*c / (2*64*27) * (L^2 * v) ≤ τ*b := by
    calc
      _ = L^3 / (64*27) * (c/2*v) := by ring
      _ ≤ L^3 / (64*27) * (τ*a) := by gcongr
      _ ≤ L^3 / (64*27) * (τ*(27*t^3)) := by gcongr
      _ = τ*((L*t)^3 / 64) := by ring
      _ ≤ _ := by gcongr
  have h₂ : τ*b ≤ (C*K+c/2) * (L^2*v) := by
    have hv' : v ≤ L^2 * v := le_mul_of_one_le_left hv.le (one_le_pow₀ hL)
    linarith [(abs_le.mp herr').1, mul_le_mul_of_nonneg_left hv' hc.le]
  exact (not_lt_of_ge (h₁.trans h₂)) (mul_lt_mul_of_pos_right hlarge (by positivity))

variable (h : HasEnergyBound ν)
include h

/-- A slow increase over a fixed block of scales forces a distant translate
with inverse pairing bounded below in the original tent's energy units. -/
theorem exists_far_tent (mms : SelectionMMS ν) (hir : SelectionSlidingInfrared ν) :
    ∃ m : ℕ, 1 ≤ m ∧ ∃ B : ℕ, 1 ≤ B ∧ ∃ ε : ℝ, 0 < ε ∧ ∀ s : ℕ, 0 < s →
      boxSusceptibility ν (s*m^4) ≤ 4 * (m : ℝ)^7 * boxSusceptibility ν s →
      ∃ z ∈ box B, z ∉ box 2 ∧ ε * ((s : ℝ)^3 / boxSusceptibility ν s) ≤
        |cross ν (tent s) (shift (s • z) (tent s))| := by
  obtain ⟨c, hc, C, hC, htent⟩ := h.exists_tent_energy_bounds hir
  obtain ⟨D, hD, htile⟩ := h.exists_tent_tiling_bound
  obtain ⟨K, hK, hratio⟩ := h.exists_susceptibility_linear_ratio mms
  -- First separate the quadratic and cubic dependence on the enlargement.
  obtain ⟨L, hL⟩ := exists_nat_gt ((C*K + c/2) * (2*64*27) / c)
  have hL₀ : 0 < L := Nat.cast_pos (α := ℝ) |>.mp (lt_trans (by positivity) hL)
  have hL₁ : 1 ≤ (L : ℝ) := by exact_mod_cast hL₀
  have hL' : C*K + c/2 < (L : ℝ)*c / (2*64*27) := by
    rw [div_lt_iff₀ hc] at hL
    linarith
  -- Then make the two linear tiling errors small compared to the first energy.
  obtain ⟨m, hm⟩ := exists_nat_gt (8 * D * (C+1) * L / c)
  have hm₀ : 0 < m := Nat.cast_pos (α := ℝ) |>.mp (lt_trans (by positivity) hm)
  have hm₁ : 1 ≤ (m : ℝ) := by exact_mod_cast hm₀
  have hm' : 8 * D * (C+1) * L ≤ c * m := by
    rw [div_lt_iff₀ hc] at hm
    linarith
  let t := m^4
  have ht : 0 < t := Nat.pow_pos hm₀
  have htL := Nat.mul_pos hL₀ ht
  let ε : ℝ := 1 / ((L : ℝ) * (m : ℝ)^4)^6
  have hε : 0 < ε := by dsimp [ε]; positivity
  refine ⟨m, hm₀, 2*(L*t), Nat.mul_pos (by decide) htL, ε, hε, ?_⟩
  intro s hs hrec
  let u := (s : ℝ)^3 / boxSusceptibility ν s
  let v := ((s*t : ℕ) : ℝ)^3 / boxSusceptibility ν (s*t)
  have hu : 0 < u := div_pos (by positivity) (ν.boxSusceptibility_pos _)
  have hv : 0 < v := div_pos (by positivity) (ν.boxSusceptibility_pos _)
  by_contra! hfar
  have hclose (a : ℕ) (ha : 0 < a) (ha' : a ≤ L*t) :
      |energy ν (tent (s*a)) - nearTrace ν s * dot (tent a) (tent a)| ≤ c/2 * v := by
    refine (htile s a hs ha (ε*u) (by positivity) ?_).trans ?_
    · intro z hz hsep
      have hz' : z ∈ box (2*(L*t)) := by
        rw [mem_box_iff_latticeRadius_le] at hz ⊢
        omega
      exact (hfar z hz' hsep).le
    · have hab : (a : ℝ) ≤ L * (m : ℝ)^4 := by exact_mod_cast ha'
      exact tiling_error hc hC hD hL₁ hm₁ hu (record_volume hm₀ hs hrec) hm'
        (htent s hs).2 (Nat.cast_pos.mpr ha) hab
  have hfirst := hclose t ht (Nat.le_mul_of_pos_left _ hL₀)
  have hsecond := hclose (L*t) htL le_rfl
  have hsmall : c * v ≤ energy ν (tent (s*t)) :=
    (htent (s*t) (Nat.mul_pos hs ht)).1
  have hbig : energy ν (tent (s*(L*t))) ≤ C * (K * (L : ℝ)^2 * v) :=
    (htent _ (Nat.mul_pos hs htL)).2.trans
      (mul_le_mul_of_nonneg_left (enlarged_volume hratio hs ht hL₀) hC.le)
  have hd : 0 < dot (tent t) (tent t) := (lt_of_lt_of_le (by positivity) (dot_tent_lower t ht))
  have hd' := dot_tent_lower (L*t) htL
  push_cast at hd'
  exact incompatible_tilings hc hL₁ hv hL' hd (dot_tent_le t ht) hd' hsmall hbig hfirst hsecond

end ConstructiveQFT.Model.Ising3D.ScalingLimit.Lattice.HasEnergyBound
end
