"""Reproduce the finite checks for Square exchanges in products of packings."""
from examples import blocks, path_contacts, residual, shapes, small
from menus import profiles
from negative import malformed, unmaximized_pairs
from upgrades import three, two

if __name__ == "__main__":
    profiles()
    two()
    three()
    small()
    residual()
    blocks()
    shapes()
    path_contacts()
    unmaximized_pairs()
    malformed()
