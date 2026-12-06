import RainbowSix.Geometry
import RainbowSix.Paths
import RainbowSix.Model
import RainbowSix.Graph
import RainbowSix.Counting
import RainbowSix.Bridge
import RainbowSix.Prefixes
import RainbowSix.Topology
import RainbowSix.Eight
import RainbowSix.Check
import RainbowSix.Discharge
import RainbowSix.Swaps
import RainbowSix.Routing
import RainbowSix.Relabel
import RainbowSix.Schedule
import RainbowSix.Ledger
import RainbowSix.Reduction
import RainbowSix.TraceBound
import RainbowSix.Palette
import RainbowSix.Theta
import RainbowSix.StrictOrder
import RainbowSix.FourCore
import RainbowSix.SevenBound
import RainbowSix.Normalize
import RainbowSix.CertPath
import RainbowSix.Realization
import RainbowSix.RootRealization
import RainbowSix.Timeline
import RainbowSix.Opposite
import RainbowSix.ReceiverFive
import RainbowSix.ArmCoverage
import RainbowSix.StarCoverage
import RainbowSix.OppositeCoverage
import RainbowSix.LocalExclusion
import RainbowSix.Charge
import RainbowSix.MainClosure
import RainbowSix.CertSound
import RainbowSix.CertExamples
import RainbowSix.CertPlans
import RainbowSix.CertStarBase
import RainbowSix.Main

#print axioms RainbowSix.flip_of_cubeAdjacent
#print axioms RainbowSix.travel_bit
#print axioms RainbowSix.counts_even_of_closed
#print axioms RainbowSix.even_cover
#print axioms RainbowSix.six_closed_face
#print axioms RainbowSix.square_opposites

#print axioms RainbowSix.four_trace_simple
#print axioms RainbowSix.six_trace_simple
#print axioms RainbowSix.adjacent_squares_outer
#print axioms RainbowSix.length_le_of_nodup_contained

#print axioms RainbowSix.Model.rooted_four_from_edge
#print axioms RainbowSix.Model.rooted_six

#print axioms RainbowSix.Graph.noSix_erase
#print axioms RainbowSix.Graph.proper_erase
#print axioms RainbowSix.Graph.k23Free_erase

#print axioms RainbowSix.erase_card_succ
#print axioms RainbowSix.degreeSum_erase_add

#print axioms RainbowSix.Graph.mem_cubeModel_options
#print axioms RainbowSix.Graph.cubeModel_degree_eq
#print axioms RainbowSix.Graph.rainbowPath_of_cubeModel
#print axioms RainbowSix.Graph.hasSix_of_cube_minDegree
#print axioms RainbowSix.Graph.cube_bipartite
#print axioms RainbowSix.Graph.cube_k23Free

#print axioms RainbowSix.Graph.walk_prefix
#print axioms RainbowSix.Graph.colors_prefix
#print axioms RainbowSix.Graph.walk_take
#print axioms RainbowSix.Graph.colors_take
#print axioms RainbowSix.Graph.rainbow_walk_bound

#print axioms RainbowSix.Graph.seven_trace_shapes
#print axioms RainbowSix.Graph.eight_trace_shape
#print axioms RainbowSix.Graph.no_nine_trace
#print axioms RainbowSix.Graph.rainbow_eight_trace_shape
#print axioms RainbowSix.Graph.rainbow_trail_length_le_eight

#print axioms RainbowSix.Graph.color_in_path_of_adj_fresh
#print axioms RainbowSix.Graph.eight_tail_palette
#print axioms RainbowSix.Graph.eight_tail_type
#print axioms RainbowSix.Graph.eight_otherTail_hasSix
#print axioms RainbowSix.Graph.eight_support_hasSix
#print axioms RainbowSix.Graph.eight_support_of_named_trace

#print axioms RainbowSix.Check.theta_colorPairs
#print axioms RainbowSix.Check.stretch_true_iff
#print axioms RainbowSix.Check.theta_two_targets_checked

#print axioms RainbowSix.Chip.capacity_identity
#print axioms RainbowSix.Chip.short_capacity
#print axioms RainbowSix.Chip.five_capacity
#print axioms RainbowSix.Chip.strict_first_step
#print axioms RainbowSix.discharge
#print axioms RainbowSix.no_seven_deficit
#print axioms RainbowSix.edge_bound_of_ledger
#print axioms RainbowSix.Graph.peel_four_core
#print axioms RainbowSix.Graph.edge_bound_from_degree_sum

#print axioms RainbowSix.Swap.next_involutive
#print axioms RainbowSix.Swap.position_injective
#print axioms RainbowSix.Swap.perm_position
#print axioms RainbowSix.Swap.unique_partner
#print axioms RainbowSix.Swap.itinerary_at_swap
#print axioms RainbowSix.Swap.sum_itineraries

#print axioms RainbowSix.Swap.graph_walk_and_colors
#print axioms RainbowSix.Swap.colorsOf_nodup
#print axioms RainbowSix.Swap.rainbow_walk_of_schedule
#print axioms RainbowSix.Swap.waits_prefix
#print axioms RainbowSix.Swap.itinerary_length_le_palette
#print axioms RainbowSix.Swap.waits_then_short
#print axioms RainbowSix.Swap.first_swap_then_short

#print axioms RainbowSix.Graph.walk_recolor
#print axioms RainbowSix.Graph.pathColors_recolor
#print axioms RainbowSix.Graph.proper_recolor
#print axioms RainbowSix.Graph.hasSix_recolor_iff
#print axioms RainbowSix.Graph.edge_color_le_bound
#print axioms RainbowSix.orderColor_injective
#print axioms RainbowSix.orderColor_first_lt
#print axioms RainbowSix.orderColor_palette_last

#print axioms RainbowSix.Graph.schedule_valid
#print axioms RainbowSix.Graph.schedule_pairwise
#print axioms RainbowSix.Graph.twice_schedule_eq_degreeSum
#print axioms RainbowSix.Swap.partition_sorted

#print axioms RainbowSix.Swap.charges_conserved
#print axioms RainbowSix.Swap.receiptMarks_length
#print axioms RainbowSix.Swap.incoming_eq_receiptMarks
#print axioms RainbowSix.Swap.concrete_discharge

#print axioms RainbowSix.Graph.degreeSum_lt_six_of_walk_cap
#print axioms RainbowSix.Graph.cube_degree_bound_without_seven_trace
#print axioms RainbowSix.Graph.cube_global_reduction

#print axioms RainbowSix.Graph.four_core_trail_le_seven
#print axioms RainbowSix.Graph.reverse_named_seven
#print axioms RainbowSix.Graph.four_core_seven_trace_shape

#print axioms RainbowSix.Graph.SevenSupport.reflect
#print axioms RainbowSix.Graph.seven_tail_color
#print axioms RainbowSix.Graph.seven_tail_degree_le_four
#print axioms RainbowSix.Graph.no_theta_in_four_core
#print axioms RainbowSix.Graph.seven_support_of_named_trace
#print axioms RainbowSix.Graph.seven_tail_four_core_degree
#print axioms RainbowSix.Graph.seven_tail_four_core_palette

#print axioms RainbowSix.Graph.hasSix_of_rainbow_theta

#print axioms RainbowSix.Graph.order_for_short_arrival

#print axioms RainbowSix.Graph.four_vertex_of_seven_trace
#print axioms RainbowSix.Graph.four_core_seven_strict_order

#print axioms RainbowSix.Graph.degreeSum_lt_of_walk_cap
#print axioms RainbowSix.Graph.cube_noSix_degreeSum_lt_seven
#print axioms RainbowSix.Graph.cube_avg_seven_hasSix

#print axioms RainbowSix.normalize_seven_cube
#print axioms RainbowSix.decode_injective_below
#print axioms RainbowSix.decode_on_axis
#print axioms RainbowSix.decode_append_axis
#print axioms RainbowSix.Check.stretch_acc
#print axioms RainbowSix.Check.through_sound
#print axioms RainbowSix.Cert.normalized_step
#print axioms RainbowSix.Cert.real_feasible
#print axioms RainbowSix.Cert.extend_axis
#print axioms RainbowSix.Cert.extend_color
#print axioms RainbowSix.Cert.decode_seven_cut
#print axioms RainbowSix.Cert.sevenRootColors_strict_iff
#print axioms RainbowSix.Cert.realize_normalized_seven
#print axioms RainbowSix.Cert.seven_actual_star
#print axioms RainbowSix.Graph.orderedWalk_arms
#print axioms RainbowSix.indexOf_lt_indexOf_iff_of_strict
#print axioms RainbowSix.Graph.ordered_opposite_splice
#print axioms RainbowSix.Graph.opposite_positions_six
#print axioms RainbowSix.Graph.opposite_receiver_six
#print axioms RainbowSix.Graph.opposite_receiver_five
#print axioms RainbowSix.Cert.finish_covers
#print axioms RainbowSix.Cert.fillStar_of_realization
#print axioms RainbowSix.Cert.oppositePlan_covers
#print axioms RainbowSix.Cert.extreme_or_interior
#print axioms RainbowSix.Cert.finite_opposite_cap
#print axioms RainbowSix.Cert.coreLocalCD_of_finite
#print axioms RainbowSix.Swap.colorsOf_strict
#print axioms RainbowSix.Swap.chargeRule_outgoing
#print axioms RainbowSix.Swap.chargeRule_opposite
#print axioms RainbowSix.Swap.selectedEvents_exchange_index
#print axioms RainbowSix.Swap.silent_against_first_move
#print axioms RainbowSix.Swap.charge_bound_with_silent_move
#print axioms RainbowSix.Graph.schedule_opposite_capacity
#print axioms RainbowSix.Graph.cube_four_core_closed_of_local
#print axioms RainbowSix.Graph.cube_edge_bound_of_local
#print axioms RainbowSix.Graph.cube_hasSix_average_six_of_local
#print axioms RainbowSix.Cert.fastMoves_eq
#print axioms RainbowSix.Cert.witness_sound
#print axioms RainbowSix.Cert.verify_sound
#print axioms RainbowSix.Cert.c_example_5_3_1
#print axioms RainbowSix.Cert.c_example_20_4_3
#print axioms RainbowSix.Cert.cPlan_count
#print axioms RainbowSix.Cert.dPlan_count
#print axioms RainbowSix.Cert.fillStar_eq_any
#print axioms RainbowSix.Cert.cExtreme_checked
#print axioms RainbowSix.Cert.dRoot_checked
#print axioms RainbowSix.Cert.all_finite_certificates
#print axioms RainbowSix.Graph.cube_edge_bound_of_certificates
#print axioms RainbowSix.Graph.cube_hasSix_average_six_of_certificates
#print axioms RainbowSix.Graph.cube_noSix_edge_bound
#print axioms RainbowSix.Graph.cube_avg_six_hasSix
