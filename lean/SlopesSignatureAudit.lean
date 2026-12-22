import SlopesIndependentBlocks
import SlopesFiniteSpec
import SlopesEq9
import SlopesNearMin
import SlopesArrayEq9
import SlopesListBudget
import SlopesAuxLaw
import SlopesAuxState
import SlopesSharedRegress
import SlopesIteration
import SlopesFold
import SlopesSublist
import SlopesEOne
import SlopesDiminishing
import SlopesPrefixes
import SlopesPrefixArrays
import SlopesGrid
import SlopesSelect
import SlopesGridBudget
import SlopesGridInfo
import SlopesLemmaE
import SlopesTensor
import SlopesWord
import SlopesLemmaD
import SlopesZeroMass
import SlopesZeroD
import SlopesMonomial
import SlopesPolynomialCount
import SlopesPolynomialSlots
import SlopesUncondition
import SlopesLetterBudget
import SlopesCInputs
import SlopesLemmaC
import SlopesRecover
import SlopesCellLaw
import SlopesMixture
import SlopesClone
import SlopesEq14
import SlopesTriangle
import SlopesEq15
import SlopesCloneIndep
import SlopesProjectionFinish
import SlopesCopyBudget
import SlopesExtension
import SlopesTheoremB
import SlopesRationalFamily
import SlopesRationalScaling
import SlopesRationalUpper
import SlopesRationalLower
import SlopesRationalExact
import SlopesRationalSeparation
import SlopesFamilyCertificate
import SlopesEmptyRational
import SlopesFullLawScope

#check ReuseEntropy.IndependentBlocks.split
#print axioms ReuseEntropy.IndependentBlocks.split
#check ReuseEntropy.IndependentBlocks.prod
#print axioms ReuseEntropy.IndependentBlocks.prod
#check ReuseEntropy.IndependentBlocks.fiber_split
#print axioms ReuseEntropy.IndependentBlocks.fiber_split
#check ReuseEntropy.IndependentBlocks.cp_side
#print axioms ReuseEntropy.IndependentBlocks.cp_side
#check ReuseEntropy.IndependentBlocks.H_side
#print axioms ReuseEntropy.IndependentBlocks.H_side
#check ReuseEntropy.IndependentBlocks.cp_left
#print axioms ReuseEntropy.IndependentBlocks.cp_left
#check ReuseEntropy.IndependentBlocks.H_left
#print axioms ReuseEntropy.IndependentBlocks.H_left
#check ReuseEntropy.IndependentBlocks.noExtraRight
#print axioms ReuseEntropy.IndependentBlocks.noExtraRight
#check ReuseEntropy.IndependentBlocks.I_add_right
#print axioms ReuseEntropy.IndependentBlocks.I_add_right
#check ReuseEntropy.IndependentBlocks.noiseMarkov_right
#print axioms ReuseEntropy.IndependentBlocks.noiseMarkov_right
#check ReuseEntropy.IndependentBlocks.I_left
#print axioms ReuseEntropy.IndependentBlocks.I_left
#check ReuseEntropy.IndependentBlocks.independent_addNoiseDPI
#print axioms ReuseEntropy.IndependentBlocks.independent_addNoiseDPI
#check SlopesFinite.support
#print axioms SlopesFinite.support
#check SlopesFinite.mem_support
#print axioms SlopesFinite.mem_support
#check SlopesFinite.SameLaw
#print axioms SlopesFinite.SameLaw
#check SlopesFinite.entropy
#print axioms SlopesFinite.entropy
#check SlopesFinite.proj
#print axioms SlopesFinite.proj
#check SlopesFinite.EntBound
#print axioms SlopesFinite.EntBound
#check SlopesFinite.CardBound
#print axioms SlopesFinite.CardBound
#check SlopesFinite.EntExponents
#print axioms SlopesFinite.EntExponents
#check SlopesFinite.CardExponents
#print axioms SlopesFinite.CardExponents
#check SlopesFinite.listEntropy
#print axioms SlopesFinite.listEntropy
#check SlopesFinite.LemmaE
#print axioms SlopesFinite.LemmaE
#check ReuseEntropy.IndependentBlocks.cp_right
#print axioms ReuseEntropy.IndependentBlocks.cp_right
#check ReuseEntropy.IndependentBlocks.H_right
#print axioms ReuseEntropy.IndependentBlocks.H_right
#check ReuseEntropy.IndependentBlocks.H_split
#print axioms ReuseEntropy.IndependentBlocks.H_split
#check ReuseEntropy.IndependentBlocks.eq9_affine
#print axioms ReuseEntropy.IndependentBlocks.eq9_affine
#check ReuseEntropy.IndependentBlocks.eq9_terms
#print axioms ReuseEntropy.IndependentBlocks.eq9_terms
#check SlopesFinite.nearMin
#print axioms SlopesFinite.nearMin
#check SlopesFinite.nearMin_budget
#print axioms SlopesFinite.nearMin_budget
#check SlopesFinite.eq6_first
#print axioms SlopesFinite.eq6_first
#check SlopesFinite.eq10_of_8_9
#print axioms SlopesFinite.eq10_of_8_9
#check ReuseEntropy.IndependentBlocks.sum_transport
#print axioms ReuseEntropy.IndependentBlocks.sum_transport
#check ReuseEntropy.IndependentBlocks.fiber_transport
#print axioms ReuseEntropy.IndependentBlocks.fiber_transport
#check ReuseEntropy.IndependentBlocks.cp_transport
#print axioms ReuseEntropy.IndependentBlocks.cp_transport
#check ReuseEntropy.IndependentBlocks.H_transport
#print axioms ReuseEntropy.IndependentBlocks.H_transport
#check ReuseEntropy.IndependentBlocks.arrayEquiv
#print axioms ReuseEntropy.IndependentBlocks.arrayEquiv
#check ReuseEntropy.IndependentBlocks.array_weights
#print axioms ReuseEntropy.IndependentBlocks.array_weights
#check ReuseEntropy.IndependentBlocks.H_arrays
#print axioms ReuseEntropy.IndependentBlocks.H_arrays
#check ReuseEntropy.IndependentBlocks.eq9_phi
#print axioms ReuseEntropy.IndependentBlocks.eq9_phi
#check SlopesFinite.expect_coordinate
#print axioms SlopesFinite.expect_coordinate
#check SlopesFinite.H_coordinate
#print axioms SlopesFinite.H_coordinate
#check SlopesFinite.listEntropy_ge
#print axioms SlopesFinite.listEntropy_ge
#check SlopesFinite.cp_unit
#print axioms SlopesFinite.cp_unit
#check SlopesFinite.sum_by_cell
#print axioms SlopesFinite.sum_by_cell
#check SlopesFinite.entropy_eq_of_sameLaw
#print axioms SlopesFinite.entropy_eq_of_sameLaw
#check SlopesFinite.H_le_entropy
#print axioms SlopesFinite.H_le_entropy
#check SlopesFinite.sameLaw_right
#print axioms SlopesFinite.sameLaw_right
#check SlopesFinite.State
#print axioms SlopesFinite.State
#check SlopesFinite.State.h
#print axioms SlopesFinite.State.h
#check SlopesFinite.State.H0
#print axioms SlopesFinite.State.H0
#check SlopesFinite.State.Φ
#print axioms SlopesFinite.State.Φ
#check SlopesFinite.State.same
#print axioms SlopesFinite.State.same
#check SlopesFinite.State.bare
#print axioms SlopesFinite.State.bare
#check SlopesFinite.State.refine
#print axioms SlopesFinite.State.refine
#check SlopesFinite.State.sum
#print axioms SlopesFinite.State.sum
#check SlopesFinite.State.same_refine
#print axioms SlopesFinite.State.same_refine
#check SlopesFinite.State.eq9_concrete
#print axioms SlopesFinite.State.eq9_concrete
#check SlopesFinite.State.single_concrete
#print axioms SlopesFinite.State.single_concrete
#check SlopesFinite.State.eq7_8_10
#print axioms SlopesFinite.State.eq7_8_10
#check SlopesFinite.State.eq6_first_and_step
#print axioms SlopesFinite.State.eq6_first_and_step
#check SlopesFinite.lemmaE_cancel
#print axioms SlopesFinite.lemmaE_cancel
#check SlopesFinite.lemmaE_zero
#print axioms SlopesFinite.lemmaE_zero
#check SlopesFinite.lemmaE_opposite
#print axioms SlopesFinite.lemmaE_opposite
#check SlopesFinite.amplifier_lt_three
#print axioms SlopesFinite.amplifier_lt_three
#check SlopesFinite.eq6_iterate
#print axioms SlopesFinite.eq6_iterate
#check SlopesFinite.State.foldIndependent
#print axioms SlopesFinite.State.foldIndependent
#check SlopesFinite.State.foldIndependent_growth
#print axioms SlopesFinite.State.foldIndependent_growth
#check SlopesFinite.added_ge_left
#print axioms SlopesFinite.added_ge_left
#check SlopesFinite.joinEquiv
#print axioms SlopesFinite.joinEquiv
#check SlopesFinite.join_weights
#print axioms SlopesFinite.join_weights
#check SlopesFinite.listEntropy_inl
#print axioms SlopesFinite.listEntropy_inl
#check SlopesFinite.renameEquiv
#print axioms SlopesFinite.renameEquiv
#check SlopesFinite.listEntropy_equiv
#print axioms SlopesFinite.listEntropy_equiv
#check SlopesFinite.embedCompl
#print axioms SlopesFinite.embedCompl
#check SlopesFinite.listEntropy_mono_embedding
#print axioms SlopesFinite.listEntropy_mono_embedding
#check SlopesFinite.listEntropy_budget
#print axioms SlopesFinite.listEntropy_budget
#check SlopesFinite.twoEquiv
#print axioms SlopesFinite.twoEquiv
#check SlopesFinite.twoMaps
#print axioms SlopesFinite.twoMaps
#check SlopesFinite.listEntropy_two
#print axioms SlopesFinite.listEntropy_two
#check SlopesFinite.lemmaE_present_sharp
#print axioms SlopesFinite.lemmaE_present_sharp
#check SlopesFinite.firstPair
#print axioms SlopesFinite.firstPair
#check SlopesFinite.lemmaE_one
#print axioms SlopesFinite.lemmaE_one
#check ReuseEntropy.IndependentBlocks.I_transport
#print axioms ReuseEntropy.IndependentBlocks.I_transport
#check ReuseEntropy.IndependentBlocks.I_side
#print axioms ReuseEntropy.IndependentBlocks.I_side
#check ReuseEntropy.IndependentBlocks.swapTail
#print axioms ReuseEntropy.IndependentBlocks.swapTail
#check ReuseEntropy.IndependentBlocks.diminishing
#print axioms ReuseEntropy.IndependentBlocks.diminishing
#check SlopesFinite.State.iidPrefix
#print axioms SlopesFinite.State.iidPrefix
#check SlopesFinite.State.iidPrefix_diminishing
#print axioms SlopesFinite.State.iidPrefix_diminishing
#check SlopesFinite.State.eq12_prefix
#print axioms SlopesFinite.State.eq12_prefix
#check SlopesFinite.State.oneArray
#print axioms SlopesFinite.State.oneArray
#check SlopesFinite.State.extendArray
#print axioms SlopesFinite.State.extendArray
#check SlopesFinite.State.iidArray
#print axioms SlopesFinite.State.iidArray
#check SlopesFinite.State.iidArray_wt
#print axioms SlopesFinite.State.iidArray_wt
#check SlopesFinite.State.iidArray_val
#print axioms SlopesFinite.State.iidArray_val
#check SlopesFinite.State.iidArray_side
#print axioms SlopesFinite.State.iidArray_side
#check SlopesFinite.State.iidPrefix_list
#print axioms SlopesFinite.State.iidPrefix_list
#check SlopesFinite.State.eq12_in_list
#print axioms SlopesFinite.State.eq12_in_list
#check SlopesFinite.Grid.Rows
#print axioms SlopesFinite.Grid.Rows
#check SlopesFinite.Grid.Sample
#print axioms SlopesFinite.Grid.Sample
#check SlopesFinite.Grid.rowLaw
#print axioms SlopesFinite.Grid.rowLaw
#check SlopesFinite.Grid.rowsLaw
#print axioms SlopesFinite.Grid.rowsLaw
#check SlopesFinite.Grid.law
#print axioms SlopesFinite.Grid.law
#check SlopesFinite.Grid.D
#print axioms SlopesFinite.Grid.D
#check SlopesFinite.Grid.rs
#print axioms SlopesFinite.Grid.rs
#check SlopesFinite.Grid.cs
#print axioms SlopesFinite.Grid.cs
#check SlopesFinite.Grid.rz
#print axioms SlopesFinite.Grid.rz
#check SlopesFinite.Grid.dropRows
#print axioms SlopesFinite.Grid.dropRows
#check SlopesFinite.Grid.headPrime
#print axioms SlopesFinite.Grid.headPrime
#check SlopesFinite.Grid.cp_split
#print axioms SlopesFinite.Grid.cp_split
#check SlopesFinite.Grid.rowFactors
#print axioms SlopesFinite.Grid.rowFactors
#check SlopesFinite.H_restrict
#print axioms SlopesFinite.H_restrict
#check SlopesFinite.Grid.Label
#print axioms SlopesFinite.Grid.Label
#check SlopesFinite.Grid.flatten
#print axioms SlopesFinite.Grid.flatten
#check SlopesFinite.Grid.flatten_weights
#print axioms SlopesFinite.Grid.flatten_weights
#check SlopesFinite.Grid.H_flat
#print axioms SlopesFinite.Grid.H_flat
#check SlopesFinite.Grid.unitEmb
#print axioms SlopesFinite.Grid.unitEmb
#check SlopesFinite.Grid.WLabel
#print axioms SlopesFinite.Grid.WLabel
#check SlopesFinite.Grid.wb
#print axioms SlopesFinite.Grid.wb
#check SlopesFinite.Grid.W_sublist
#print axioms SlopesFinite.Grid.W_sublist
#check SlopesFinite.Grid.W_budget
#print axioms SlopesFinite.Grid.W_budget
#check SlopesFinite.Grid.noPrime
#print axioms SlopesFinite.Grid.noPrime
#check SlopesFinite.Grid.dropPrime
#print axioms SlopesFinite.Grid.dropPrime
#check SlopesFinite.Grid.H_target
#print axioms SlopesFinite.Grid.H_target
#check SlopesFinite.Grid.rowEmb
#print axioms SlopesFinite.Grid.rowEmb
#check SlopesFinite.Grid.rowPlus
#print axioms SlopesFinite.Grid.rowPlus
#check SlopesFinite.Grid.rowTotal
#print axioms SlopesFinite.Grid.rowTotal
#check SlopesFinite.Grid.H_row
#print axioms SlopesFinite.Grid.H_row
#check SlopesFinite.Grid.H_raw
#print axioms SlopesFinite.Grid.H_raw
#check SlopesFinite.Grid.blockMI
#print axioms SlopesFinite.Grid.blockMI
#check SlopesFinite.lemmaE
#print axioms SlopesFinite.lemmaE
#check SlopesFinite.State.Iso
#print axioms SlopesFinite.State.Iso
#check SlopesFinite.State.tensor
#print axioms SlopesFinite.State.tensor
#check SlopesFinite.State.h_Iso
#print axioms SlopesFinite.State.h_Iso
#check SlopesFinite.State.tensorIso
#print axioms SlopesFinite.State.tensorIso
#check SlopesFinite.State.phi_Iso
#print axioms SlopesFinite.State.phi_Iso
#check SlopesFinite.State.relabelTensor
#print axioms SlopesFinite.State.relabelTensor
#check SlopesFinite.State.flattenTensor
#print axioms SlopesFinite.State.flattenTensor
#check SlopesFinite.State.unitTensor
#print axioms SlopesFinite.State.unitTensor
#check SlopesFinite.State.consTensor
#print axioms SlopesFinite.State.consTensor
#check SlopesFinite.State.tensor_growth_fin
#print axioms SlopesFinite.State.tensor_growth_fin
#check SlopesFinite.State.tensor_growth
#print axioms SlopesFinite.State.tensor_growth
#check SlopesFinite.State.Word
#print axioms SlopesFinite.State.Word
#check SlopesFinite.State.wordCard
#print axioms SlopesFinite.State.wordCard
#check SlopesFinite.State.wordMap
#print axioms SlopesFinite.State.wordMap
#check SlopesFinite.State.idWord
#print axioms SlopesFinite.State.idWord
#check SlopesFinite.State.wordId
#print axioms SlopesFinite.State.wordId
#check SlopesFinite.State.wordComm
#print axioms SlopesFinite.State.wordComm
#check SlopesFinite.State.lemmaD
#print axioms SlopesFinite.State.lemmaD
#check SlopesFinite.ZeroMass.rawFiber
#print axioms SlopesFinite.ZeroMass.rawFiber
#check SlopesFinite.ZeroMass.rawCp
#print axioms SlopesFinite.ZeroMass.rawCp
#check SlopesFinite.ZeroMass.rawH
#print axioms SlopesFinite.ZeroMass.rawH
#check SlopesFinite.ZeroMass.sum_embed
#print axioms SlopesFinite.ZeroMass.sum_embed
#check SlopesFinite.ZeroMass.raw_fiber_trim
#print axioms SlopesFinite.ZeroMass.raw_fiber_trim
#check SlopesFinite.ZeroMass.raw_H_trim
#print axioms SlopesFinite.ZeroMass.raw_H_trim
#check SlopesFinite.ZeroMass.Active
#print axioms SlopesFinite.ZeroMass.Active
#check SlopesFinite.ZeroMass.incl
#print axioms SlopesFinite.ZeroMass.incl
#check SlopesFinite.ZeroMass.zero_off
#print axioms SlopesFinite.ZeroMass.zero_off
#check SlopesFinite.ZeroMass.trimmed
#print axioms SlopesFinite.ZeroMass.trimmed
#check SlopesFinite.ZeroMass.incl2
#print axioms SlopesFinite.ZeroMass.incl2
#check SlopesFinite.ZeroMass.inclPi
#print axioms SlopesFinite.ZeroMass.inclPi
#check SlopesFinite.ZeroMass.lemmaE_nonnegative
#print axioms SlopesFinite.ZeroMass.lemmaE_nonnegative
#check SlopesFinite.ZeroMass.lemmaD_nonnegative
#print axioms SlopesFinite.ZeroMass.lemmaD_nonnegative
#check SlopesFinite.Polynomial.Alphabet
#print axioms SlopesFinite.Polynomial.Alphabet
#check SlopesFinite.Polynomial.Tag
#print axioms SlopesFinite.Polynomial.Tag
#check SlopesFinite.Polynomial.Slot
#print axioms SlopesFinite.Polynomial.Slot
#check SlopesFinite.Polynomial.letter
#print axioms SlopesFinite.Polynomial.letter
#check SlopesFinite.Polynomial.plain
#print axioms SlopesFinite.Polynomial.plain
#check SlopesFinite.Polynomial.signed
#print axioms SlopesFinite.Polynomial.signed
#check SlopesFinite.Polynomial.signed_prefix
#print axioms SlopesFinite.Polynomial.signed_prefix
#check SlopesFinite.Polynomial.pad
#print axioms SlopesFinite.Polynomial.pad
#check SlopesFinite.Polynomial.pad_value
#print axioms SlopesFinite.Polynomial.pad_value
#check SlopesFinite.Polynomial.pad_tags
#print axioms SlopesFinite.Polynomial.pad_tags
#check SlopesFinite.Polynomial.capacity
#print axioms SlopesFinite.Polynomial.capacity
#check SlopesFinite.Polynomial.slot_tags
#print axioms SlopesFinite.Polynomial.slot_tags
#check SlopesFinite.Polynomial.signed_slots
#print axioms SlopesFinite.Polynomial.signed_slots
#check SlopesFinite.Polynomial.labels
#print axioms SlopesFinite.Polynomial.labels
#check SlopesFinite.Polynomial.labels_size
#print axioms SlopesFinite.Polynomial.labels_size
#check SlopesFinite.Polynomial.labels_recover
#print axioms SlopesFinite.Polynomial.labels_recover
#check SlopesFinite.Polynomial.getLength
#print axioms SlopesFinite.Polynomial.getLength
#check SlopesFinite.Polynomial.ofFn_getLength
#print axioms SlopesFinite.Polynomial.ofFn_getLength
#check SlopesFinite.Polynomial.support_card
#print axioms SlopesFinite.Polynomial.support_card
#check SlopesFinite.Polynomial.Tokens
#print axioms SlopesFinite.Polynomial.Tokens
#check SlopesFinite.Polynomial.token_card
#print axioms SlopesFinite.Polynomial.token_card
#check SlopesFinite.Polynomial.token_nonempty
#print axioms SlopesFinite.Polynomial.token_nonempty
#check SlopesFinite.Polynomial.listWord
#print axioms SlopesFinite.Polynomial.listWord
#check SlopesFinite.Polynomial.lettersProduct
#print axioms SlopesFinite.Polynomial.lettersProduct
#check SlopesFinite.Polynomial.word_product
#print axioms SlopesFinite.Polynomial.word_product
#check SlopesFinite.Polynomial.word_of_product
#print axioms SlopesFinite.Polynomial.word_of_product
#check SlopesFinite.Polynomial.pad_neutral
#print axioms SlopesFinite.Polynomial.pad_neutral
#check SlopesFinite.Polynomial.monomialMap
#print axioms SlopesFinite.Polynomial.monomialMap
#check SlopesFinite.Polynomial.polynomialMap
#print axioms SlopesFinite.Polynomial.polynomialMap
#check SlopesFinite.Polynomial.negativeSign
#print axioms SlopesFinite.Polynomial.negativeSign
#check SlopesFinite.Polynomial.tokenMap
#print axioms SlopesFinite.Polynomial.tokenMap
#check SlopesFinite.Polynomial.sum_sign
#print axioms SlopesFinite.Polynomial.sum_sign
#check SlopesFinite.Polynomial.sum_tokens
#print axioms SlopesFinite.Polynomial.sum_tokens
#check SlopesFinite.Polynomial.token_rep
#print axioms SlopesFinite.Polynomial.token_rep
#check SlopesFinite.Polynomial.polynomial_slots
#print axioms SlopesFinite.Polynomial.polynomial_slots
#check SlopesFinite.paired_entropy
#print axioms SlopesFinite.paired_entropy
#check SlopesFinite.paired_unconditional
#print axioms SlopesFinite.paired_unconditional
#check SlopesFinite.uncondition_pair
#print axioms SlopesFinite.uncondition_pair
#check SlopesFinite.sameLaw_comp
#print axioms SlopesFinite.sameLaw_comp
#check SlopesFinite.sameLaw_iid
#print axioms SlopesFinite.sameLaw_iid
#check SlopesFinite.State.sumIsoLeft
#print axioms SlopesFinite.State.sumIsoLeft
#check SlopesFinite.State.cost
#print axioms SlopesFinite.State.cost
#check SlopesFinite.State.list_increment
#print axioms SlopesFinite.State.list_increment
#check SlopesFinite.State.list_total
#print axioms SlopesFinite.State.list_total
#check SlopesFinite.State.total_except
#print axioms SlopesFinite.State.total_except
#check SlopesFinite.Polynomial.gain
#print axioms SlopesFinite.Polynomial.gain
#check SlopesFinite.Polynomial.E0
#print axioms SlopesFinite.Polynomial.E0
#check SlopesFinite.Polynomial.bare_cost
#print axioms SlopesFinite.Polynomial.bare_cost
#check SlopesFinite.Polynomial.original_budget
#print axioms SlopesFinite.Polynomial.original_budget
#check SlopesFinite.Polynomial.letter_comm
#print axioms SlopesFinite.Polynomial.letter_comm
#check SlopesFinite.Polynomial.map_order
#print axioms SlopesFinite.Polynomial.map_order
#check SlopesFinite.Polynomial.remove_error
#print axioms SlopesFinite.Polynomial.remove_error
#check SlopesFinite.Polynomial.gain_zero
#print axioms SlopesFinite.Polynomial.gain_zero
#check SlopesFinite.Polynomial.lemmaC
#print axioms SlopesFinite.Polynomial.lemmaC
#check SlopesFinite.Recover.cond_mono
#print axioms SlopesFinite.Recover.cond_mono
#check SlopesFinite.Recover.H_nonnegative
#print axioms SlopesFinite.Recover.H_nonnegative
#check SlopesFinite.Recover.obs_mono
#print axioms SlopesFinite.Recover.obs_mono
#check SlopesFinite.Recover.decoder
#print axioms SlopesFinite.Recover.decoder
#check SlopesFinite.Recover.H_cond_chain
#print axioms SlopesFinite.Recover.H_cond_chain
#check SlopesFinite.Cells.Cell
#print axioms SlopesFinite.Cells.Cell
#check SlopesFinite.Cells.sum_cell
#print axioms SlopesFinite.Cells.sum_cell
#check SlopesFinite.Cells.mass_positive
#print axioms SlopesFinite.Cells.mass_positive
#check SlopesFinite.Cells.conditional
#print axioms SlopesFinite.Cells.conditional
#check SlopesFinite.Cells.conditional_fiber
#print axioms SlopesFinite.Cells.conditional_fiber
#check SlopesFinite.Cells.fibersum
#print axioms SlopesFinite.Cells.fibersum
#check SlopesFinite.Cells.conditional_entropy
#print axioms SlopesFinite.Cells.conditional_entropy
#check SlopesFinite.Mixture.mix
#print axioms SlopesFinite.Mixture.mix
#check SlopesFinite.Mixture.marginal
#print axioms SlopesFinite.Mixture.marginal
#check SlopesFinite.Mixture.joint
#print axioms SlopesFinite.Mixture.joint
#check SlopesFinite.Mixture.H_mix
#print axioms SlopesFinite.Mixture.H_mix
#check SlopesFinite.Clone.mass
#print axioms SlopesFinite.Clone.mass
#check SlopesFinite.Clone.uncell
#print axioms SlopesFinite.Clone.uncell
#check SlopesFinite.Clone.rebuilt_weight
#print axioms SlopesFinite.Clone.rebuilt_weight
#check SlopesFinite.Clone.Samples
#print axioms SlopesFinite.Clone.Samples
#check SlopesFinite.Clone.law
#print axioms SlopesFinite.Clone.law
#check SlopesFinite.Clone.fiber_mix
#print axioms SlopesFinite.Clone.fiber_mix
#check SlopesFinite.Clone.left_marg
#print axioms SlopesFinite.Clone.left_marg
#check SlopesFinite.Clone.right_marg
#print axioms SlopesFinite.Clone.right_marg
#check SlopesFinite.Clone.observed
#print axioms SlopesFinite.Clone.observed
#check SlopesFinite.Clone.first
#print axioms SlopesFinite.Clone.first
#check SlopesFinite.Clone.second
#print axioms SlopesFinite.Clone.second
#check SlopesFinite.Clone.cond_pair
#print axioms SlopesFinite.Clone.cond_pair
#check SlopesFinite.Clone.condition_independence
#print axioms SlopesFinite.Clone.condition_independence
#check SlopesFinite.Clone.observed_first
#print axioms SlopesFinite.Clone.observed_first
#check SlopesFinite.Clone.observed_second
#print axioms SlopesFinite.Clone.observed_second
#check SlopesFinite.Clone.eq14
#print axioms SlopesFinite.Clone.eq14
#check SlopesFinite.Polynomial.marginalL
#print axioms SlopesFinite.Polynomial.marginalL
#check SlopesFinite.Polynomial.same_product
#print axioms SlopesFinite.Polynomial.same_product
#check SlopesFinite.Polynomial.triangle
#print axioms SlopesFinite.Polynomial.triangle
#check SlopesFinite.Clone.cellState
#print axioms SlopesFinite.Clone.cellState
#check SlopesFinite.Clone.avg
#print axioms SlopesFinite.Clone.avg
#check SlopesFinite.Clone.avg_gain
#print axioms SlopesFinite.Clone.avg_gain
#check SlopesFinite.Clone.avg_mono
#print axioms SlopesFinite.Clone.avg_mono
#check SlopesFinite.Clone.avg_E0
#print axioms SlopesFinite.Clone.avg_E0
#check SlopesFinite.Clone.eq15
#print axioms SlopesFinite.Clone.eq15
#check SlopesFinite.Clone.cross_ent
#print axioms SlopesFinite.Clone.cross_ent
#check SlopesFinite.Clone.first_pairH
#print axioms SlopesFinite.Clone.first_pairH
#check SlopesFinite.Clone.second_pairH
#print axioms SlopesFinite.Clone.second_pairH
#check SlopesFinite.Clone.first_indep
#print axioms SlopesFinite.Clone.first_indep
#check SlopesFinite.Clone.first_given
#print axioms SlopesFinite.Clone.first_given
#check SlopesFinite.Clone.shuffled
#print axioms SlopesFinite.Clone.shuffled
#check SlopesFinite.Clone.projection_cost
#print axioms SlopesFinite.Clone.projection_cost
#check SlopesFinite.Clone.entropy_first
#print axioms SlopesFinite.Clone.entropy_first
#check SlopesFinite.Clone.first_H
#print axioms SlopesFinite.Clone.first_H
#check SlopesFinite.Clone.first_key
#print axioms SlopesFinite.Clone.first_key
#check SlopesFinite.Clone.second_key
#print axioms SlopesFinite.Clone.second_key
#check SlopesFinite.Clone.swappedH
#print axioms SlopesFinite.Clone.swappedH
#check SlopesFinite.Clone.second_budget
#print axioms SlopesFinite.Clone.second_budget
#check SlopesFinite.Clone.extension
#print axioms SlopesFinite.Clone.extension
#check SlopesFinite.Polynomial.theoremB
#print axioms SlopesFinite.Polynomial.theoremB
#check SlopesFinite.Worst.step
#print axioms SlopesFinite.Worst.step
#check SlopesFinite.Worst.p
#print axioms SlopesFinite.Worst.p
#check SlopesFinite.Worst.base
#print axioms SlopesFinite.Worst.base
#check SlopesFinite.Worst.M
#print axioms SlopesFinite.Worst.M
#check SlopesFinite.Worst.omitOne
#print axioms SlopesFinite.Worst.omitOne
#check SlopesFinite.Worst.numerator
#print axioms SlopesFinite.Worst.numerator
#check SlopesFinite.Worst.r
#print axioms SlopesFinite.Worst.r
#check SlopesFinite.Worst.s
#print axioms SlopesFinite.Worst.s
#check SlopesFinite.Worst.step_pos
#print axioms SlopesFinite.Worst.step_pos
#check SlopesFinite.Worst.p_large
#print axioms SlopesFinite.Worst.p_large
#check SlopesFinite.Worst.coprime_step
#print axioms SlopesFinite.Worst.coprime_step
#check SlopesFinite.Worst.pairwise_aux
#print axioms SlopesFinite.Worst.pairwise_aux
#check SlopesFinite.Worst.pairwise
#print axioms SlopesFinite.Worst.pairwise
#check SlopesFinite.Worst.oddCoprime
#print axioms SlopesFinite.Worst.oddCoprime
#check SlopesFinite.Worst.omit_mul
#print axioms SlopesFinite.Worst.omit_mul
#check SlopesFinite.Worst.coprime_numerator
#print axioms SlopesFinite.Worst.coprime_numerator
#check SlopesFinite.Worst.M_pos
#print axioms SlopesFinite.Worst.M_pos
#check SlopesFinite.Worst.exact_denominator
#print axioms SlopesFinite.Worst.exact_denominator
#check SlopesFinite.Worst.displayed_target
#print axioms SlopesFinite.Worst.displayed_target
#check SlopesFinite.Worst.scaled_monomial
#print axioms SlopesFinite.Worst.scaled_monomial
#check SlopesFinite.Worst.scaled_polynomial
#print axioms SlopesFinite.Worst.scaled_polynomial
#check SlopesFinite.Worst.eval_abs_bound
#print axioms SlopesFinite.Worst.eval_abs_bound
#check SlopesFinite.Worst.scaled_family
#print axioms SlopesFinite.Worst.scaled_family
#check SlopesFinite.Worst.given
#print axioms SlopesFinite.Worst.given
#check SlopesFinite.Worst.exponent_injective
#print axioms SlopesFinite.Worst.exponent_injective
#check SlopesFinite.Worst.given_height
#print axioms SlopesFinite.Worst.given_height
#check SlopesFinite.Worst.given_degree
#print axioms SlopesFinite.Worst.given_degree
#check SlopesFinite.Worst.given_evaluates
#print axioms SlopesFinite.Worst.given_evaluates
#check SlopesFinite.Worst.one_bounded
#print axioms SlopesFinite.Worst.one_bounded
#check SlopesFinite.Worst.rat_den_le
#print axioms SlopesFinite.Worst.rat_den_le
#check SlopesFinite.Worst.base_pos
#print axioms SlopesFinite.Worst.base_pos
#check SlopesFinite.Worst.M_eq
#print axioms SlopesFinite.Worst.M_eq
#check SlopesFinite.Worst.r_small
#print axioms SlopesFinite.Worst.r_small
#check SlopesFinite.Worst.lower_degree
#print axioms SlopesFinite.Worst.lower_degree
#check SlopesFinite.Worst.big_base
#print axioms SlopesFinite.Worst.big_base
#check SlopesFinite.Worst.representation
#print axioms SlopesFinite.Worst.representation
#check SlopesFinite.Worst.complexity_of_base
#print axioms SlopesFinite.Worst.complexity_of_base
#check SlopesFinite.Worst.complexity_exact
#print axioms SlopesFinite.Worst.complexity_exact
#check SlopesFinite.Worst.eventually_exact
#print axioms SlopesFinite.Worst.eventually_exact
#check SlopesFinite.Worst.r_den
#print axioms SlopesFinite.Worst.r_den
#check SlopesFinite.Worst.coords_inj
#print axioms SlopesFinite.Worst.coords_inj
#check SlopesFinite.Worst.coord_good
#print axioms SlopesFinite.Worst.coord_good
#check SlopesFinite.Worst.p_le_base
#print axioms SlopesFinite.Worst.p_le_base
#check SlopesFinite.Worst.base_lt_if_two
#print axioms SlopesFinite.Worst.base_lt_if_two
#check SlopesFinite.Worst.target_good
#print axioms SlopesFinite.Worst.target_good
#check SlopesFinite.Worst.family_certificate
#print axioms SlopesFinite.Worst.family_certificate
#check SlopesFinite.Worst.example_22_values
#print axioms SlopesFinite.Worst.example_22_values
#check SlopesFinite.Worst.example_22_complexity
#print axioms SlopesFinite.Worst.example_22_complexity
#check SlopesFinite.Worst.empty_vars_C
#print axioms SlopesFinite.Worst.empty_vars_C
#check SlopesFinite.Worst.empty_vars_height
#print axioms SlopesFinite.Worst.empty_vars_height
#check SlopesFinite.Worst.reduced_height_iff
#print axioms SlopesFinite.Worst.reduced_height_iff
#check SlopesFinite.Worst.empty_complexity_iff
#print axioms SlopesFinite.Worst.empty_complexity_iff
#check SlopesFinite.Worst.empty_complexity_formula
#print axioms SlopesFinite.Worst.empty_complexity_formula
#check SlopesFinite.ZeroMass.rawEntropy
#print axioms SlopesFinite.ZeroMass.rawEntropy
#check SlopesFinite.ZeroMass.trimmed_entropy
#print axioms SlopesFinite.ZeroMass.trimmed_entropy
#check SlopesFinite.ZeroMass.raw_of_law
#print axioms SlopesFinite.ZeroMass.raw_of_law
#check SlopesFinite.ZeroMass.entBound_iff_raw
#print axioms SlopesFinite.ZeroMass.entBound_iff_raw
#check SlopesFinite.ZeroMass.theoremB_nonnegative
#print axioms SlopesFinite.ZeroMass.theoremB_nonnegative
#print SlopesFinite.LemmaE
