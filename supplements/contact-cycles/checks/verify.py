"""Verification entry point."""
from check_cycles import check
from examples import controls, longer, odd_example, run_chains, saturation
from pair_charges import check_charges
from pairing import small
from savings import check_savings
from sharper import examples as savings_examples

check()
check_savings()
check_charges()
small()
savings_examples()
saturation()
odd_example()
run_chains()
longer()
controls()
