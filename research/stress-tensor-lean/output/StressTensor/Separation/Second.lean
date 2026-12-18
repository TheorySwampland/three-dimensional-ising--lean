module

public import StressTensor.Separation.First

/-! A second application of the first collision, now with one additional
spectator, permits the angular order to exceed any fixed radial order. -/

@[expose] public section
noncomputable section
namespace StressTensor.Separation

open Filter QFTInfra.Foundation
open scoped Topology

variable {Δ τ : ℝ} {s : ℕ → Finset ℝ} {E : MatrixElement} {D X : Set (Point 2)}
    {a b c : Fin 4} {z : Point 2} {t : ℝ}

theorem offset_move (z w : Point 2) (t r : ℝ) (u : ℂ) :
    offset (offset z w t r) w (t*r) u = offset z w t ((r : ℂ) * (1+u)) := by
  rw [offset,offset,offset,mul_add,mul_one,map_add,← Complex.real_smul,map_smul,
    smul_add,mul_smul,add_assoc]

theorem single_shifted (he : Symmetric E) (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ≠ b)
    (z w : Point 2) (t r : ℝ) :
    (fun u => single (B E b z) a (offset z w t r)
      (offset (offset z w t r) w (t*r) u)) =
    fun u => (2 : ℂ) * shifted (double E a b z w t) r u := by
  funext u
  rw [single,offset_move,orbit_pair he ha hb hab,shifted,double,double]
  push_cast
  rfl

theorem Stable.second (h : Stable Δ τ s E D) (htau : τ ≠ 0) (ho : IsOpen X)
    (hw : Window X) (hd : X ⊆ D) (hp : pairs E X)
    (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ≠ b) (hz : z ∈ X) (w : Point 2)
    (ht : 0 < t) (he : Expansion Δ s (double E a b z w t)
      (fun u => normalization Δ τ t * single E (op a b) z (offset z w t u))) (m : ℕ) :
    ∀ᶠ r : ℝ in 𝓝[>] 0, topJet m (shifted (double E a b z w t) r) = 0 := by
  have hn : ∀ᶠ r : ℝ in 𝓝[>] 0, offset z w t r ∈ remove X z z := by
    simpa only [mul_one] using offset_near ho hz w ht one_ne_zero
  filter_upwards [he.shifted_smooth m,hn] with r hr hx
  have hh := (Stable.rule (h.bond (hd hz) hb)).first htau (remove_open ho z z) (hw.remove z z)
    (remove_subset hd z z) (hp.insert hw hb hz) ha hx w m (t*r)
  rw [single_shifted h.rule.symmetric ha hb hab,topJet_const_mul hr] at hh
  exact (mul_eq_zero.mp hh).resolve_left (by norm_num)

theorem Stable.ray (h : Stable Δ τ s E D) (hΔ : 0 < Δ) (htau : τ ≠ 0) (ho : IsOpen X)
    (hw : Window X) (hd : X ⊆ D) (hp : pairs E X)
    (hc : c ≠ 0) (hz : z ∈ X) (w : Point 2) (n : ℕ) :
    jet n (fun r : ℝ => single E c z (z + r • plane w 1)) = 0 := by
  obtain ⟨a,b,ha,hb,hab,rfl⟩ := split_nonzero c hc
  obtain ⟨t,ht,he⟩ := (Eventually.and (eventually_mem_nhdsWithin (s := Set.Ioi (0 : ℝ)))
    (h.rule.expansion a b ha hb hab z (hd hz) w)).exists
  have hh := he.trace hΔ (h.second htau ho hw hd hp ha hb hab hz w ht he) n
  let f := fun r : ℝ => single E (op a b) z (z + r • plane w 1)
  have hg := (h.rule.analytic _ hc z (hd hz)).analytic (hd hz)
  have hf : ContDiffAt ℝ n f 0 :=
    ContDiffAt.comp 0 (g := single E (op a b) z) (f := fun r : ℝ => z + r • plane w 1)
      (by simpa using (hg.contDiffAt : ContDiffAt ℝ n _ z)) (by fun_prop)
  have hs : ContDiffAt ℝ n (fun r : ℝ => f (r*t)) 0 := ContDiffAt.comp 0
    (g := f) (f := fun r : ℝ => r*t) (by simpa using hf) (by fun_prop)
  have eq (r : ℝ) : single E (op a b) z (offset z w t r) = f (r*t) := by
    rw [offset,plane_real,← mul_smul,mul_comm]
  simp_rw [eq] at hh
  rw [jet_const_mul hs, jet_scale hf] at hh
  exact (mul_eq_zero.mp ((mul_eq_zero.mp hh).resolve_left
    (normalization_ne ht htau Δ))).resolve_left
      (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr (show 0 < t from ht).ne'))

theorem Stable.local_zero (h : Stable Δ τ s E D) (hΔ : 0 < Δ) (htau : τ ≠ 0)
    (ho : IsOpen X) (hw : Window X) (hd : X ⊆ D) (hp : pairs E X)
    (hc : c ≠ 0) (hz : z ∈ X) : ∀ x ∈ D, single E c z x = 0 :=
  (h.rule.analytic _ hc _ (hd hz)).zero (hd hz)
    (zero_near_of_jets ((h.rule.analytic _ hc _ (hd hz)).analytic (hd hz))
      (h.ray hΔ htau ho hw hd hp hc hz))

/-- Both endpoints now move independently in the chamber, with the
spectator orbits still excluded. Their coincidence is also allowed. -/
theorem Stable.pair_zero (h : Stable Δ τ s E D) (hΔ : 0 < Δ) (htau : τ ≠ 0)
    (ho : IsOpen X) (hn : X.Nonempty) (hw : Window X) (hd : X ⊆ D) (hp : pairs E X)
    (hc : c ≠ 0) {x y : Point 2} (hx : x ∈ D) (hy : y ∈ D) : C E c x y [] = 0 := by
  obtain ⟨z,hz⟩ := hn
  have he : ∀ᶠ v in 𝓝 z, single E c y v = 0 := by
    filter_upwards [ho.mem_nhds hz] with v hv
    rw [single, Symmetric.swap_end h.rule.symmetric]
    exact h.local_zero hΔ htau ho hw hd hp hc hv y hy
  exact Complex.ofReal_eq_zero.mp ((h.rule.analytic _ hc _ hy).zero (hd hz) he x hx)

end StressTensor.Separation
end
