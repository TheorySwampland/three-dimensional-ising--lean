module

public import UniqueCFT.Conformal.Spectrum.Resolvent
public import UniqueCFT.Conformal.Domain.SpatialGNS

/-! The single-field data used to promote algebraic locality to
strong commutation. The commutator with energy is controlled on the
positive heat core by the field of the differentiated test. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.GNS.Spectrum.Edge

open QFTInfra.Foundation QFTInfra.WightmanAxiom QFTModel.Ising3D
open Diamond.Domain Entropy.PulseWord.Algebra
open scoped InnerProductSpace

abbrev clock (R : WightmanFamily 2) := timeGroup R Diamond.time
abbrev H (R : WightmanFamily 2) := energy (clock R)
abbrev hot (R : WightmanFamily 2) := Magnetic.core (timeHeat R)

structure Regular (R : WightmanFamily 2) (f : RealTest) where
  A : space R → space R
  seed : Magnetic.Seed (positiveSpectrum R Diamond.time time_future) A
  small : Magnetic.SmallCommutator (timeHeat R) A
  agreement : Magnetic.Matches R f A
  C : ℝ
  nonneg : 0 ≤ C
  derivative : ∀ z ∈ hot R, A z ∈ (clock R).generatorDomain ∧
    ‖H R (A z) - A (H R z)‖ ≤ C * (‖z‖ + ‖H R z‖)

variable {R : WightmanFamily 2} {f : RealTest}

theorem hot_mem {x : space R} (hx : x ∈ hot R) : x ∈ (clock R).generatorDomain := by
  obtain ⟨t,ht,y,rfl⟩ := hx
  exact timeHeat_mem R _ ht y

theorem energy_zero (R : WightmanFamily 2) : (0 : space R) ∈ (clock R).generatorDomain ∧
    H R 0 = 0 := zero_energy_of_fixed _ (fun _ => map_zero _)

theorem energy_add {x y : space R} (hx : x ∈ (clock R).generatorDomain)
    (hy : y ∈ (clock R).generatorDomain) :
    x+y ∈ (clock R).generatorDomain ∧ H R (x+y) = H R x + H R y := by
  apply energy_derivative_eq
  simp only [map_add,smul_add]
  exact (hasDerivAt_energy _ hx).fun_add (hasDerivAt_energy _ hy)

theorem energy_smul (c : ℂ) {x : space R} (hx : x ∈ (clock R).generatorDomain) :
    c • x ∈ (clock R).generatorDomain ∧ H R (c • x) = c • H R x := by
  apply energy_derivative_eq
  simp only [map_smul,smul_comm Complex.I c]
  exact (hasDerivAt_energy _ hx).const_smul c

theorem graph_single {x y z : space R} (hy : Double.pair x y ∈ graph R f)
    (hz : Double.pair x z ∈ graph R f) : y = z := by
  apply (family R).eq_of_vector_inner
  intro u
  have he : ⟪y,vector R u⟫_ℂ = ⟪z,vector R u⟫_ℂ :=
    (graph_pairing R hy u).symm.trans (graph_pairing R hz u)
  exact (inner_conj_symm ..).symm.trans ((congrArg (starRingEnd ℂ) he).trans (inner_conj_symm ..))

theorem test_bound {F : space R → space R} (T : TestField (timeHeat R) f F) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ (clock R).generatorDomain, ‖F x‖ ≤ C * (‖x‖ + ‖H R x‖) := by
  obtain ⟨C,hC⟩ := T.energy_bound
  refine ⟨|C|,abs_nonneg _,fun x hx => ?_⟩
  have h₀ : F 0 = 0 := graph_single (field_core T (energy_zero R).1) (graph R f).zero_mem
  have h := hC x hx 0 (energy_zero R).1
  change ‖F x - F 0‖ ≤ C * (‖x-0‖ + ‖H R x - H R 0‖) at h
  rw [h₀,(energy_zero R).2,sub_zero,sub_zero,sub_zero] at h
  exact h.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity))

namespace Regular
variable (F : Regular R f)

def value := Magnetic.extension (timeHeat R) F.A

def testField : TestField (timeHeat R) f F.value := ⟨F.seed.closed F.small,F.agreement⟩

include F in
theorem essential : Essential R f := essential_of_heat F.seed F.small F.agreement

theorem hot_eq {x : space R} (hx : x ∈ hot R) : F.value x = F.A x :=
  (Magnetic.extension_core (positiveSpectrum R Diamond.time time_future) F.seed.symmetric hx).2

theorem mem_graph {x : space R} (hx : x ∈ (clock R).generatorDomain) :
    Double.pair x (F.value x) ∈ graph R f := field_core F.testField hx

theorem hot_graph {x : space R} (hx : x ∈ hot R) :
    Double.pair x (F.A x) ∈ graph R f := by
  rw [← F.hot_eq hx]
  exact F.mem_graph (hot_mem hx)

theorem symmetric {x y : space R} (hx : x ∈ (clock R).generatorDomain)
    (hy : y ∈ (clock R).generatorDomain) :
    ⟪F.value x,y⟫_ℂ = ⟪x,F.value y⟫_ℂ :=
  graph_symmetric (F.mem_graph hx) (F.mem_graph hy)

theorem value_zero : F.value 0 = 0 :=
  graph_single (F.mem_graph (energy_zero R).1) (graph R f).zero_mem

theorem value_add {x y : space R} (hx : x ∈ (clock R).generatorDomain)
    (hy : y ∈ (clock R).generatorDomain) : F.value (x+y) = F.value x + F.value y :=
  graph_single (F.mem_graph (energy_add hx hy).1)
    ((graph R f).add_mem (F.mem_graph hx) (F.mem_graph hy))

theorem value_smul (c : ℂ) {x : space R} (hx : x ∈ (clock R).generatorDomain) :
    F.value (c • x) = c • F.value x :=
  graph_single (F.mem_graph (energy_smul c hx).1) ((graph R f).smul_mem c (F.mem_graph hx))

end Regular

variable {A : RealTest →ₗ[ℝ] ℝ → space R → space R}

theorem regular_of_spatial (P : Magnetic.Spatial (positiveSpectrum R Diamond.time time_future) A)
    (hm : ∀ g : RealTest, HasCompactSupport (⇑g) →
      Magnetic.Matches R g (Magnetic.integrated R A g))
    (hf : HasCompactSupport (⇑f)) : Nonempty (Regular R f) := by
  let g := Magnetic.derivativeTest f
  have hg : HasCompactSupport (⇑g) := Magnetic.derivativeTest_compact hf
  let F := Classical.choice (P.exists_slice hf)
  let G := Classical.choice (P.exists_slice hg)
  let G' := Classical.choice (P.exists_slice (Magnetic.derivativeTest_compact hg))
  let B := Magnetic.integrated R A g
  let T : TestField (timeHeat R) g (Magnetic.extension (timeHeat R) B) :=
    ⟨G.seed.closed (G.seed.small (G.motion G' (P.derivative hg))),hm g hg⟩
  obtain ⟨C,hC,hb⟩ := test_bound T
  refine ⟨⟨Magnetic.integrated R A f,F.seed,F.seed.small (F.motion G (P.derivative hf)),
    hm f hf,C,hC,?_⟩⟩
  intro z hz
  have he := hb z (hot_mem hz)
  have h₁ : Magnetic.extension (timeHeat R) B z = B z :=
    (Magnetic.extension_core (positiveSpectrum R Diamond.time time_future) G.seed.symmetric hz).2
  rw [h₁] at he
  obtain ⟨s,hs,x,rfl⟩ := hz
  have hh := F.seed.generator (B := fun y => Complex.I • B y) hs x (by
    rw [smul_smul,Complex.I_mul_I,neg_smul,one_smul]
    exact F.derivative G (P.derivative hf) (Magnetic.mem_core _ hs x))
  refine ⟨hh.1,(congrArg (fun v => ‖v‖) hh.2).trans_le ?_⟩
  simpa only [norm_smul,Complex.norm_I,one_mul] using! he

end UniqueCFT.GNS.Spectrum.Edge
end
