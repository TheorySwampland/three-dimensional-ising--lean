module

public import UniqueCFT.Lattice.Contact.Induced
public import UniqueCFT.Lattice.Contact.LayerPin
public import UniqueCFT.Lattice.Erasure.Force

/-! A local volume bound for the residual agreement graph after
a signed component has been deleted. The common normalization cancels,
so the comparison can be summed over arbitrary deletion records. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Contact

open ConstructiveQFT.Model.Ising3D.ScalingLimit DSS
open IsingI Harnack
open UniqueCFT.Erasure

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {ν : CriticalState} {K D₀ s : ℕ} {C : ℝ} {a : Site → V} {o : Site} {x : V} {J : Finset V}

/-- Hits on J are controlled by the expected mass in the even window.
Arbitrary nonnegative residual penalties may remain outside the buffer. -/
theorem MeanBound.residual_sum (m : MeanBound.{0} ν K D₀ C)
    (g : RandomCurrent.Graph V E) (D : Finset V) (k : V → ℝ)
    (hD₀ : 1 ≤ D₀) (hK : 4 * D₀ ≤ K) (hs : 0 < s)
    (H : Intact (coupling g) a o (K * s)) (hx : Outside a o (K * s) x)
    (hbox : ∀ i, latticeRadius (i - o) ≤ K * s → a i ∈ D)
    (hk : 0 ≤ k) (hzero : ∀ i, latticeRadius (i - o) ≤ K * s → k (a i) = 0)
    (hxD : x ∈ D) (hJ : J.Nonempty)
    (hJbox : ∀ v ∈ J, ∃ i, latticeRadius (i - o) ≤ s ∧ a i = v) :
    residualSum g D k x J ≤ 2 * C / volumeScale ν s *
      ∑ v ∈ (evenCube o (3 * (D₀ * s))).image a, residualSum g D k x {v} := by
  let I := evenCube o (3 * (D₀ * s))
  let Z := ∑ S ∈ D.powerset, Erasure.residual g D k S
  have hZ : 0 < Z := residual_sum_pos g D k
  have hs' : s ≤ K * s := Nat.le_mul_of_pos_left _ (by omega)
  have hI (i : Site) (hi : i ∈ I) : latticeRadius (i - o) ≤ K * s := by
    have hi' := mem_cube.mp (Finset.mem_filter.mp hi).1
    have hl := Nat.mul_le_mul_right s hK
    rw [Nat.mul_assoc] at hl
    omega
  have hinj : Set.InjOn a I := fun i hi j hj => H.inj i j (hI i hi) (hI j hj)
  have hj : J ⊆ D := by
    intro v hv
    obtain ⟨i, hi, rfl⟩ := hJbox _ hv
    exact hbox i (hi.trans hs')
  let Q (b : Bool) (i : Site) :=
    correlation (network g D k) 0 (b, x) (true, a i) +
      correlation (network g D k) 0 (b, x) (false, a i)
  let p (b : Bool) := plusMean (network g D k) (bothSheets J) (b, x)
  let k' (v : V) := if v ∈ D then k v else 0
  have hk' : 0 ≤ k' := fun v => ite_nonneg (hk v) le_rfl
  have hz (i : Site) (hi : latticeRadius (i - o) ≤ K * s) : k' (a i) = 0 := by
    simp [k', hzero _ hi]
  have hm (b : Bool) : p b ≤ C / volumeScale ν s * ∑ i ∈ I, Q b i :=
    m.layer_plus (Wiring.couplingOn_nonneg g D) hk' hs
      (H.induced g D hbox) hx hz hJbox b
  have hpair : (∑ i ∈ I, (Q true i + Q false i)) =
      4 * ((∑ i ∈ I, residualSum g D k x {a i}) / Z) := by
    rw [Finset.sum_div, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    unfold Z
    rw [pair_layer_identity g D k hxD (hbox _ (hI i hi))]
    unfold Q
    ring
  rw [Finset.sum_image hinj]
  apply (div_le_div_iff_of_pos_right hZ).mp
  refine (residualSum_le_pinned g D k x hj).trans ?_
  rw [pinned_layer_identity g D k hxD hj hJ]
  refine (div_le_div_of_nonneg_right (add_le_add (hm true) (hm false)) (by norm_num)).trans_eq ?_
  rw [← mul_add, ← Finset.sum_add_distrib, hpair]
  unfold I
  ring

end UniqueCFT.Contact
end
